import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20859 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263037575208) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 1130494775867523092) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748119) (lf 7010591491709087449108) (lf 119311441748119) (lf 119311441748119)) (lf 3457321)) (node (node (lf 112711552966797) (lf 1035922480751755308) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 1130511270018580522) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15504007331) (lf 882795693897973796) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 109959619280968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819308705) (lf 720650713478463496) (lf 12819308705) (lf 12819308705)) (node (lf 15906676941) (lf 972878681561825336) (lf 15906676941) (lf 15906676941)) (lf 125356405981236)) (node (node (lf 55528894308389) (lf 8855491117547673960538) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502109321) (lf 666609717644263436) (lf 119310502109321) (lf 119310502109321)) (lf 2056379) (lf 15436071014))) (node (node (node (lf 1089541) (lf 119855223881768) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 137998776385558) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769417) (lf 7969741119849947774998) (lf 66526963769417) (lf 66526963769417)) (lf 3424567)) (node (node (lf 1204243) (lf 981883681256456244) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 138001058086968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008066820014244) (lf 7010591501604692099110) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3383707)) (node (node (lf 88521223397525) (lf 981896875395989580) (lf 88521223397525) (lf 88521223397525)) (node (lf 124258908405955) (lf 7969741112153366380552) (lf 124258908405955) (lf 124258908405955)) (node (lf 974899) (lf 7382827102) (lf 974899) (lf 974899)) (lf 12483035194)) (node (node (lf 30239724216359) (lf 136347898544224) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 6494001588452941152268) (lf 15906480269) (lf 15906480269)) (lf 991329) (lf 774704906270769180))) (node (node (node (lf 13221601413) (lf 131949851967528) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 1130496975696117792) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 6789149501329412243482) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663)) (node (node (lf 46732801187861) (lf 963870384271835190) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 138003205701720) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273498697) (lf 972868784883318822) (lf 57731273498697) (lf 57731273498697)) (lf 10469769244)) (node (node (lf 2214846487) (lf 1117009263874277460) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 828737103193374728) (lf 125908377215173) (lf 125908377215173)) (lf 2056371) (lf 14227865684)) (node (node (lf 31339370061863) (lf 1130491476527284232) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295916691) (lf 6125012668180596998164) (lf 14295916691) (lf 14295916691)) (lf 3178765) (lf 963856090620674076))) (node (node (node (lf 1122436) (lf 7896161321232462676012) (lf 1122436) (lf 1122436)) (node (lf 12282388627) (lf 137999716040740) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451359) (lf 747687702794911780) (lf 69825364451359) (lf 69825364451359)) (lf 3359067)) (node (node (lf 1237015) (lf 1035930177333149754) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 6493920521460625080328) (lf 1548461) (lf 1548461)) (node (lf 66527500509225) (lf 882802290967740464) (lf 66527500509225) (lf 66527500509225)) (lf 16107044904)) (node (node (lf 2885984291) (lf 1035945568885276758) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 74773770780680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712130775) (lf 125358956118106)) (node (node (lf 89464347826477860678582308) (lf 1130485979237498892) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 121510599237781) (lf 7231862348601457147924) (lf 121510599237781) (lf 121510599237781)) (lf 3277079) (lf 1026915279751708712)))) (node (node (node (node (lf 548875) (lf 1080973869248479272) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 137998642003988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 135254427492502) (lf 81370169262100) (lf 135254427492502) (lf 135254427492502)) (lf 3457325)) (node (node (lf 112161730035853) (lf 6863008549512073887796) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638441930775) (lf 138000118644778) (lf 34638441930775) (lf 34638441930775)) (node (lf 57731139264581) (lf 972867685774458916) (lf 57731139264581) (lf 57731139264581)) (lf 3482023)) (node (node (lf 102814874558611) (lf 1026930674659786824) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685025441) (lf 738665110377365512) (lf 12685025441) (lf 12685025441)) (node (lf 62129856929895) (lf 107759119417412) (lf 62129856929895) (lf 62129856929895)) (lf 12080627764)) (node (node (lf 125905692565667) (lf 1035953265466703968) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 6125012663782550487052) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 16107159664))) (node (node (node (lf 4630585349) (lf 136347495694376) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1130494776270176282) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136903762043093) (lf 828744801788035094) (lf 136903762043093) (lf 136903762043093)) (lf 3440955)) (node (node (lf 10134659219) (lf 8634112153373526245428) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 138001460576318) (lf 1515577) (lf 1515577)) (node (lf 57731273252903) (lf 7969822193439333613606) (lf 57731273252903) (lf 57731273252903)) (lf 1032199)) (node (node (lf 121506572230805) (lf 8855464088253328293964) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505183301) (lf 6789167505832317108232) (lf 55530505183301) (lf 55530505183301)) (lf 1666396739890462770) (lf 117661166649416)) (node (node (lf 88859811120685952419553286) (lf 9150639028225121796196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679561) (lf 7969759128750899150860) (lf 1679561) (lf 1679561)) (lf 3195139) (lf 8412526031313100505116))) (node (node (node (lf 73735) (lf 7379508371979579588652) (lf 73735) (lf 73735)) (node (lf 91882494582086001678942224) (lf 137999447277600) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 137453652033690) (lf 855768597904474138) (lf 137453652033690) (lf 137453652033690)) (lf 3260747)) (node (node (lf 99516339626131) (lf 8855464076158700388406) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911276699) (lf 5460866824533992112136) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755017) (lf 91266445197350) (lf 66527500755017) (lf 66527500755017)) (lf 136349911810076)) (node (node (lf 4228112411) (lf 1035944470984310868) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 855758702970912776) (lf 117111747289221) (lf 117111747289221)) (lf 9224480056518695862450) (lf 131955623329876)) (node (node (lf 57728185999399) (lf 1130500272620437512) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 7969687075554907602964) (lf 1744981) (lf 1744981)) (lf 3293453) (lf 85770363469852))) (node (node (node (lf 1638537) (lf 954857687458938924) (lf 1638537) (lf 1638537)) (node (lf 1482805) (lf 1130504672680280102) (lf 1482805) (lf 1482805)) (node (lf 6510338081) (lf 747687705479266340) (lf 6510338081) (lf 6510338081)) (lf 3277151)) (node (node (lf 10256777031044682629126) (lf 954873080621727816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 666607518621007880) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098570) (lf 855785090578890808) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100067101294636)) (node (node (lf 12013838499) (lf 1026938371241181270) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 5903624713299868942348) (lf 48933166964805) (lf 48933166964805)) (lf 16577650871) (lf 15301640288)) (node (node (lf 58827831877675) (lf 1130494775330652172) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406036) (lf 738671709728833556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277083) (lf 1116987273641295912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554675683368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1130493676490096662) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 7010456384819777716246) (lf 48934106603593) (lf 48934106603593)) (lf 3375413)) (node (node (lf 385055) (lf 918833286473154612) (lf 385055) (lf 385055)) (node (lf 93696104703966975552176150) (lf 138000521019440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 13134550210374361710628) (lf 765703203097755686) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473779)) (node (node (lf 119859250954395) (lf 1053952272424058952) (lf 119859250954395) (lf 119859250954395)) (node (lf 104466222547104) (lf 738665113061720072) (lf 104466222547104) (lf 104466222547104)) (node (lf 61030076833839) (lf 107759119614020) (lf 61030076833839) (lf 61030076833839)) (lf 119858981978166)) (node (node (lf 125905692565637) (lf 1080990361923141728) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7969687071156861091852) (lf 1679437) (lf 1679437)) (lf 8523735135) (lf 963856087935942684))) (node (node (node (lf 4630683653) (lf 1117018059967332392) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 1130507970409906202) (lf 3288719399) (lf 3288719399)) (node (lf 1117012018962530504) (lf 82470351978518) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3547567)) (node (node (lf 10403111059) (lf 8855274924974350483510) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 138001863524420) (lf 66524279119913) (lf 66524279119913)) (node (lf 16510673122) (lf 855775194974240806) (lf 16510673122) (lf 16510673122)) (lf 126450683084811)) (node (node (lf 121506840682637) (lf 963886874932985940) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 7010555456314998652936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007251) (lf 136352864600136)) (node (node (lf 15436406946) (lf 1117019159881777254) (lf 15436406946) (lf 15436406946)) (node (lf 16107798728) (lf 828739303558807564) (lf 16107798728) (lf 16107798728)) (lf 3350935) (lf 7896026204447548293148))) (node (node (node (lf 1122313) (lf 8412535047308448284716) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1130494776941264932) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 6789149504627947126816) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 117108525670533) (lf 1116992771602710582) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 6493884492663606050824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129454227529) (lf 792726999885283370) (lf 62129454227529) (lf 62129454227529)) (lf 12214255656)) (node (node (lf 6375858207) (lf 1117009264277127252) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 882780300735184904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007221) (lf 14362083414)) (node (node (lf 57727649128485) (lf 137997836664840) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522515988) (lf 6789122476433113088020) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687) (lf 819749693805658152))) (node (node (node (lf 352267) (lf 963864886713696300) (lf 352267) (lf 352267)) (node (lf 11363446580124630417428) (lf 137999849963558) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6778806339) (lf 7969786163542802956324) (lf 6778806339) (lf 6778806339)) (lf 3391845)) (node (node (lf 14362534034) (lf 963880279876485192) (lf 14362534034) (lf 14362534034)) (node (lf 11732412989545260630046) (lf 6789077433839769534472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1126029664987136170) (lf 882806688343162936) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 125355869110316)) (node (node (lf 15235080355) (lf 1035947767908532314) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 6493920523659648335884) (lf 48933166964745) (lf 48933166964745)) (lf 66527500640313) (lf 16643981408)) (node (node (lf 129205167038635) (lf 1130507969470382092) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761367) (lf 7969741118750436147220) (lf 1761367) (lf 1761367)) (lf 3244321) (lf 900819985864507432)))) (node (node (node (node (lf 1335443) (lf 1026938369496236072) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1130504671606538262) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882121) (lf 7969732112650693017622) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 3288473613) (lf 954862085505450036) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 138000521347120) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099008066820260036) (lf 7969786164642314584102) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251)) (node (node (lf 18143888236565) (lf 954875277631717452) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 7010510420318724866056) (lf 5033730115) (lf 5033730115)) (node (lf 7584210993) (lf 7382745158) (lf 7584210993) (lf 7584210993)) (lf 128655075131446)) (node (node (lf 1026915284114751620) (lf 1117021358502264928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738501) (lf 720652910891106316) (lf 14832738501) (lf 14832738501)) (lf 1040505) (lf 6862963500321660567580))) (node (node (node (lf 11074084997) (lf 126452293746728) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 137999044902938) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 6789122479731647971354) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 14161240211) (lf 918834387998048310) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 16845226054) (lf 16711622839) (lf 16711622839)) (node (lf 16510673062) (lf 882796793409601574) (lf 16510673062) (lf 16510673062)) (lf 109961632350236)) (node (node (lf 8117414157133615939724) (lf 981901275455766612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 792708308187611144) (lf 125907840311491) (lf 125907840311491)) (lf 2023635) (lf 126457528238156)) (node (node (lf 26940786663461) (lf 1130480481410842632) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 6051207677487115059220) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 8855274910680699322396))) (node (node (node (lf 9740205138888510980100) (lf 9150485875051465343020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550840499) (lf 1130511269615927332) (lf 12550840499) (lf 12550840499)) (node (lf 53332690034775) (lf 972865487422292000) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 954848892909928580) (lf 8486484160886587736122) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107381) (lf 5903624711100845686792) (lf 12685107381) (lf 12685107381)) (node (lf 57731139051561) (lf 972870984980430890) (lf 57731139051561) (lf 57731139051561)) (lf 786472)) (node (node (lf 10625756950164884652048) (lf 8634058128869695373398) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167501956) (lf 972852292208902152) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7986798679) (lf 131955757547606)) (node (node (lf 31339370061833) (lf 137997836943368) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311307530437) (lf 6272631656766815633428) (lf 119311307530437) (lf 119311307530437)) (lf 3195157) (lf 954857684640038952))) (node (node (node (lf 80999653353768227677749252) (lf 94566456492076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 137999850258470) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789635) (lf 855774096133701668) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 32437539397651) (lf 1026930672914923592) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819316918) (lf 5903651732698609958920) (lf 12819316918) (lf 12819316918)) (node (lf 15906726061) (lf 101162049650744) (lf 15906726061) (lf 15906726061)) (lf 100067638165556)) (node (node (lf 1351717) (lf 1026940570264436826) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 666609715362562060) (lf 57729259970569) (lf 57729259970569)) (lf 1121531563521802424) (lf 131956697071716)) (node (node (lf 128655344107691) (lf 137998105427980) (lf 128655344107691) (lf 128655344107691)) (node (lf 52232641470535) (lf 765693307493105684) (lf 52232641470535) (lf 52232641470535)) (lf 3227943) (lf 963872580610506792))))) (node (node (node (node (node (lf 286725) (lf 109957605818408) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 1130496974890811412) (lf 26941055131661) (lf 26941055131661)) (node (lf 135254427492562) (lf 828743701605318676) (lf 135254427492562) (lf 135254427492562)) (lf 3162411)) (node (node (lf 94568470126724) (lf 8855491092258906521644) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 138000118366250) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15772442819) (lf 972867685371658276) (lf 15772442819) (lf 15772442819)) (lf 3260783)) (node (node (lf 85232590831888008332066826) (lf 8486529204579442917448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819243169) (lf 6125057697579801018376) (lf 12819243169) (lf 12819243169)) (node (lf 15906676909) (lf 101162452582456) (lf 15906676909) (lf 15906676909)) (lf 126455917625396)) (node (node (lf 55528894341157) (lf 1053962168028708954) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270217) (lf 666609718046916620) (lf 14564270217) (lf 14564270217)) (lf 2056429) (lf 136355146301546))) (node (node (node (lf 872488965) (lf 125351037239336) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 137998776516630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12691792317210438565960) (lf 747680007824130070) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178809)) (node (node (lf 1543675923) (lf 981883683269722164) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 138001058168888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 7231952430489609371686) (lf 1892455) (lf 1892455)) (lf 327691)) (node (node (lf 88521223397517) (lf 1080976068271931468) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 747672311242735624) (lf 1613893) (lf 1613893)) (lf 811091) (lf 128655343566906)) (node (node (lf 56628540153895) (lf 8855473108646722584676) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 6789149493632830849036) (lf 121509793800333) (lf 121509793800333)) (lf 925793) (lf 6715425576528734748700))) (node (node (node (lf 11074183301) (lf 136347898544168) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1130500274231050272) (lf 1450033) (lf 1450033)) (node (lf 137453719216338) (lf 7969741122048971030554) (lf 137453719216338) (lf 137453719216338)) (lf 3162443)) (node (node (lf 46732801122309) (lf 981884780768084022) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 16845176926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731273498665) (lf 91266445033510) (lf 57731273498665) (lf 57731273498665)) (lf 125354795368476)) (node (node (lf 4228128799) (lf 116556689047636) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 828737104535552008) (lf 117111478853765) (lf 117111478853765)) (lf 1859795) (lf 125358553464916)) (node (node (lf 26940786663433) (lf 1130493675550572552) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698602707) (lf 6493947549655459119124) (lf 14698602707) (lf 14698602707)) (lf 3195149) (lf 8634058096983858167836))) (node (node (node (lf 13422895236) (lf 954857685445673004) (lf 13422895236) (lf 13422895236)) (node (lf 12550824099) (lf 1130496976098770982) (lf 12550824099) (lf 12550824099)) (node (lf 12913288357932669026334) (lf 7969741127546529169444) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3440987)) (node (node (lf 47832446984211) (lf 1053944575842664506) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548445) (lf 7010429355525432049672) (lf 1548445) (lf 1548445)) (node (lf 1925227) (lf 96764003139632) (lf 1925227) (lf 1925227)) (lf 16643981352)) (node (node (lf 2886000675) (lf 1080981565830070358) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504451858438) (lf 74774173515784) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16712130743) (lf 126458467762266)) (node (node (lf 89464347826474012186542088) (lf 1130488178260787212) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119311307415701) (lf 738671707447132180) (lf 119311307415701) (lf 119311307415701)) (lf 3293463) (lf 1035922479140667432)))) (node (node (node (node (lf 286739) (lf 1117002666804314152) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 137998642298900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135254360342678) (lf 972858889681436692) (lf 135254360342678) (lf 135254360342678)) (lf 3178801)) (node (node (lf 918828892453707908) (lf 819754094670823476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 138000118693930) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731139018789) (lf 972867686445547556) (lf 57731139018789) (lf 57731139018789)) (lf 3359091)) (node (node (lf 120409073885339) (lf 8634112164368642523208) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416589985) (lf 7969732104954111623176) (lf 12416589985) (lf 12416589985)) (node (lf 69826572574827) (lf 107759119450180) (lf 69826572574827) (lf 69826572574827)) (lf 112162400469046)) (node (node (lf 125906229436579) (lf 1080989262411497568) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175256454401242972170) (lf 6789095450437302304780) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1941693) (lf 16644030584))) (node (node (node (lf 1409392645) (lf 8456503336) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1130496975293464602) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762043081) (lf 828744802190688278) (lf 136903762043081) (lf 136903762043081)) (lf 3211583)) (node (node (lf 10403094675) (lf 1053941277307781172) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 138001460740158) (lf 31339772813353) (lf 31339772813353)) (node (lf 61029808136231) (lf 828753597209968678) (lf 61029808136231) (lf 61029808136231)) (lf 1032203)) (node (node (lf 88521223348365) (lf 8855473095452583051340) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 765686710423339016) (lf 55531042054213) (lf 55531042054213)) (lf 2023669) (lf 119860189937736)) (node (node (lf 88859811120685952352403462) (lf 9150666049822886068324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974477) (lf 765688909446594572) (lf 1974477) (lf 1974477)) (lf 3219847) (lf 810733703289798684))) (node (node (node (lf 188423) (lf 810742499382820908) (lf 188423) (lf 188423)) (node (lf 11216124826914795094032) (lf 137999447310368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832853205) (lf 882790196339834906) (lf 14832853205) (lf 14832853205)) (lf 3375437)) (node (node (lf 117108525670547) (lf 1035927978309894198) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 5682227753418909384712) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500754985) (lf 91266847850534) (lf 66527500754985) (lf 66527500754985)) (lf 10470015004)) (node (node (lf 6375596059) (lf 8855491114249139077204) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 882780298453483528) (lf 125907840311429) (lf 125907840311429)) (lf 2040053) (lf 136353669906516)) (node (node (lf 57727112241161) (lf 1130504670667014152) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 693635713455046676) (lf 46734814781461) (lf 46734814781461)) (lf 3162383) (lf 8855464061865049227292))) (node (node (node (lf 13422895236) (lf 963864884700430380) (lf 13422895236) (lf 13422895236)) (node (lf 31339638464533) (lf 1130507971215212582) (lf 31339638464533) (lf 31339638464533)) (node (lf 1859683) (lf 7969759141945038684196) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 8043744296414825070664) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 6051207670890045292552) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098538) (lf 855785091249979448) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116559775957036)) (node (node (lf 15235063971) (lf 1035945570495938646) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 6051198665889813790732) (lf 57729259987013) (lf 57729259987013)) (lf 1117028512710705334) (lf 15435874400)) (node (node (lf 90067113590792198824411146) (lf 1130496974353940492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9002984002601856041108) (lf 6494001592850987663380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293467) (lf 94566456066088)))) (node (node (node (node (lf 1204357) (lf 1026937269984591912) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 1130494776001740822) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426882133) (lf 693636812295585814) (lf 66526426882133) (lf 66526426882133)) (lf 3391797)) (node (node (lf 9961448981879765155846) (lf 918833288486420532) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 101717107957927) (lf 138000521052208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603336999258325028) (lf 6789194543922755797030) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547)) (node (node (lf 981886983818403986) (lf 9150666034429723279432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442483872) (lf 6272640657369000624136) (lf 103366442483872) (lf 103366442483872)) (node (lf 69826438324271) (lf 118753564753990) (lf 69826438324271) (lf 69826438324271)) (lf 12214599734)) (node (node (lf 125906229436549) (lf 1117019159478976608) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 6051252709085342334988) (lf 42336231399437) (lf 42336231399437)) (lf 8523735103) (lf 981870486713860124))) (node (node (node (lf 4630814725) (lf 125352782102568) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 137999044624410) (lf 4228259887) (lf 4228259887)) (node (lf 136354006221000) (lf 972859989864153110) (lf 136354006221000) (lf 136354006221000)) (lf 3178821)) (node (node (lf 12013723795) (lf 900819989488533558) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 16844931142) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 135255434215590) (lf 855775195645329446) (lf 135255434215590) (lf 135255434215590)) (lf 126452293746699)) (node (node (lf 121506572181645) (lf 8855401042256591503444) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 792708305905909768) (lf 117111478853827) (lf 117111478853827)) (lf 2007219) (lf 13422805064)) (node (node (lf 126456052375714) (lf 1080992561886003306) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 828739304632549388) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 819740900531290140))) (node (node (node (lf 40134925950981) (lf 8855256905078282829868) (lf 40134925950981) (lf 40134925950981)) (node (lf 3959857203) (lf 1130496975964553252) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 747685505382268960) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 117110136348821) (lf 7896125300132025040954) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224218816401005428890) (lf 6789032397843495747592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454227497) (lf 828755796904312874) (lf 62129454227497) (lf 62129454227497)) (lf 12482723880)) (node (node (lf 1318945) (lf 981902372954128470) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 972852292208869384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023543) (lf 125358687682646)) (node (node (lf 31338833158153) (lf 137997836697608) (lf 31338833158153) (lf 31338833158153)) (node (lf 1531270608053633044) (lf 720657308937617428) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455) (lf 837764092583575592))) (node (node (node (lf 614411) (lf 981879283209945132) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 1130522264866586662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181492323) (lf 792723701350400036) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 117659959222418) (lf 981894676372734024) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732696719070832476190) (lf 675614715594063880) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16175177963) (lf 882806689014251576) (lf 16175177963) (lf 16175177963)) (lf 126455380754476)) (node (node (lf 12013887651) (lf 1080983764853325914) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 6789068428839538032652) (lf 57729259986953) (lf 57729259986953)) (lf 136905775325369) (lf 1032288)) (node (node (lf 129205167022243) (lf 137998105133068) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775721031) (lf 747678908312502292) (lf 52232775721031) (lf 52232775721031)) (lf 3277089) (lf 963870381587218472)))) (node (node (node (node (lf 1597587) (lf 117656200593448) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1130507970141470742) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287332425) (lf 6494001593950499291158) (lf 53332287332425) (lf 53332287332425)) (lf 3522869)) (node (node (lf 2214731785) (lf 8043744285419708792884) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 1130507972423172152) (lf 135802102669479) (lf 135802102669479)) (node (lf 1099008066820260004) (lf 792724800190939174) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075)) (node (node (lf 18143888236557) (lf 954875279644983372) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 7231871349203642138632) (lf 5033746499) (lf 5033746499)) (node (lf 16175177905) (lf 6980091978) (lf 16175177905) (lf 16175177905)) (lf 131953610063926)) (node (node (lf 1026919682161262724) (lf 128651317035104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480325) (lf 7969714092754625363980) (lf 15906480325) (lf 15906480325)) (lf 1040497) (lf 7527046286976412385308))) (node (node (node (lf 13221568645) (lf 1080992560946429992) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 137999044952090) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 720660607472500762) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 954863183003811894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 16845094986) (lf 16711622837) (lf 16711622837)) (node (lf 135255434215590) (lf 972868784883286054) (lf 135255434215590) (lf 135255434215590)) (lf 116558702215196)) (node (node (lf 8117414155484147122316) (lf 1035944469373648980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 7010591485112017682440) (lf 125908377182403) (lf 125908377182403)) (lf 2023603) (lf 131955086458956)) (node (node (lf 31338833174565) (lf 1130484879457419272) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430150867) (lf 7969669061156398088212) (lf 14430150867) (lf 14430150867)) (lf 3260681) (lf 8855392004271011168284))) (node (node (node (lf 79791760605864921497911300) (lf 900814491930394668) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170915) (lf 137999715713060) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 87967910314016) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 954862087519248530) (lf 8634058113476532584506) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107373) (lf 6051198663690790535176) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642313) (lf 93465468452906) (lf 66528037642313) (lf 66528037642313)) (lf 15301640232)) (node (node (lf 1319068) (lf 8855419057754612645974) (lf 1319068) (lf 1319068)) (node (lf 56630687899719) (lf 74773770616840) (lf 56630687899719) (lf 56630687899719)) (lf 7986798647) (lf 136353804124246)) (node (node (lf 57728186064937) (lf 137997836992520) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311307530389) (lf 6493992585651732906004) (lf 119311307530389) (lf 119311307530389)) (lf 3162391) (lf 963864884028997672))) (node (node (node (lf 81000833945388945089052676) (lf 8634112148975479734316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 1130500274902138922) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789603) (lf 882795691884707876) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 50029725442067) (lf 1053952271081799752) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819341497) (lf 6789095448238279049224) (lf 12819341497) (lf 12819341497)) (node (lf 16175177957) (lf 101162452303928) (lf 16175177957) (lf 16175177957)) (lf 109963242962996)) (node (node (lf 29139809902627) (lf 8634112174264247173210) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745161) (lf 666609715630997516) (lf 57730333745161) (lf 57730333745161)) (lf 136905573990584) (lf 15301853284)) (node (node (lf 1053944578930204834) (lf 1130485979774369812) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 65427317907527) (lf 7010555462912068419604) (lf 65427317907527) (lf 65427317907527)) (lf 3260711) (lf 981886979388424232))))) (node (node (node (node (node (lf 548869) (lf 1026930672914726952) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1130500273425743892) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761685926038) (lf 828743702679060500) (lf 118761685926038) (lf 118761685926038)) (lf 3195179)) (node (node (lf 112160656171140) (lf 9150638997438796218412) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 138000118399018) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 90166933372964) (lf 15772442787) (lf 15772442787)) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 8855464086054305038408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685090993) (lf 6493992579054663139336) (lf 12685090993) (lf 12685090993)) (node (lf 15906480301) (lf 972881980096708670) (lf 15906480301) (lf 15906480301)) (lf 128654940913716)) (node (node (lf 88253503491431971867082756) (lf 1080983765792981082) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118760746287240) (lf 5682272791614206427148) (lf 118760746287240) (lf 118760746287240)) (lf 2056413) (lf 15704506474))) (node (node (node (lf 1409359877) (lf 126450683084840) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1130491477735243802) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691900407449987498068) (lf 747680008495218710) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3277113)) (node (node (lf 1812111379) (lf 1116991671688233012) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 138001058218040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029942616135) (lf 828753595599355942) (lf 61029942616135) (lf 61029942616135)) (lf 14227767303)) (node (node (lf 121506840682651) (lf 1117004865827766348) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530236715075) (lf 747672311913824264) (lf 55530236715075) (lf 55530236715075)) (lf 811059) (lf 12483280954)) (node (node (lf 88858040197222780681601030) (lf 9150621013826612281444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 7969741114352389636108) (lf 130305886822541) (lf 130305886822541)) (lf 3162371) (lf 7527082315773431414812))) (node (node (node (lf 13221666949) (lf 6715425585324827770924) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 1130504672277626912) (lf 62125695672361) (lf 62125695672361)) (node (lf 137453719216282) (lf 7231952423892539605018) (lf 137453719216282) (lf 137453719216282)) (lf 3195211)) (node (node (lf 10182836931262867980292) (lf 1116992771199860790) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414162721943142426) (lf 16845226078) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454243913) (lf 972868785286086694) (lf 62129454243913) (lf 62129454243913)) (lf 126454307012636)) (node (node (lf 6375612447) (lf 8634112170965712289876) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 828737105206640648) (lf 125907571875973) (lf 125907571875973)) (lf 1859763) (lf 126458065109076)) (node (node (lf 57727649128487) (lf 1130494775062216712) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134467) (lf 6789095454835348815892) (lf 14430134467) (lf 14430134467)) (lf 3244301) (lf 981870489130188828))) (node (node (node (lf 13422895236) (lf 8412670155297269645356) (lf 13422895236) (lf 13422895236)) (node (lf 12550824083) (lf 1130500274633703462) (lf 12550824083) (lf 12550824083)) (node (lf 12913288357382577635358) (lf 747687704405524516) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3473755)) (node (node (lf 47832447049751) (lf 918844283602698312) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 7969660047360073564168) (lf 12685058221) (lf 12685058221)) (node (lf 61030076801099) (lf 972874282441457712) (lf 61030076801099) (lf 61030076801099)) (lf 1032232)) (node (node (lf 11208532131) (lf 1117010363385905238) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 5534689831825006821388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781975) (lf 131956025983066)) (node (node (lf 1400875) (lf 1130491476795719692) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 7969732111551181389844) (lf 121510330671253) (lf 121510330671253)) (lf 3326231) (lf 1053936877918584872)))) (node (node (node (node (lf 548883) (lf 109959619084328) (lf 548883) (lf 548883)) (node (lf 1351106279510409228) (lf 1130488178931875862) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1777753) (lf 972858890352525332) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 253969) (lf 8412535051706494795828) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 1130504673351368752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727339076) (lf 90167336304676) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391859)) (node (node (lf 102265051635858) (lf 9150620998433449492552) (lf 102265051635858) (lf 102265051635858)) (node (lf 104466222612656) (lf 738665111987978248) (lf 104466222612656) (lf 104466222612656)) (node (lf 69826572574823) (lf 972885277960503364) (lf 69826572574823) (lf 69826572574823)) (lf 116560447045686)) (node (node (lf 99517413499013) (lf 1117018059967332448) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328511995280900106) (lf 7010456379322219577356) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1810621) (lf 774704900767809564))) (node (node (node (lf 2483134469) (lf 1035953265466703912) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1130500273828397082) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136903762026697) (lf 855766398881218582) (lf 136903762026697) (lf 136903762026697)) (lf 3277119)) (node (node (lf 12013707411) (lf 1116991672091082804) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 138001460822078) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118798918) (lf 828753597881057318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1053928081825431559)) (node (node (lf 121506840682645) (lf 1080976069211586636) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 765686710825992200) (lf 55531042086981) (lf 55531042086981)) (lf 2056437) (lf 13422559304)) (node (node (lf 127005875298467) (lf 1080989263351119972) (lf 127005875298467) (lf 127005875298467)) (node (lf 1974473) (lf 7969786150348663422988) (lf 1974473) (lf 1974473)) (lf 3252619) (lf 6863008536317934354460))) (node (node (node (lf 319495) (lf 7822239236948668891180) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 137999447474208) (lf 16174686381) (lf 16174686381)) (node (lf 14832853197) (lf 972862188887408666) (lf 14832853197) (lf 14832853197)) (lf 3440973)) (node (node (lf 117110136283283) (lf 1053942376819408950) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029098) (lf 5903588682303826657288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273269289) (lf 91266847932454) (lf 57731273269289) (lf 57731273269289)) (lf 11543085096)) (node (node (lf 4228112407) (lf 1053958869493825620) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 7969876220142187741192) (lf 125908377182341) (lf 125908377182341)) (lf 2007269) (lf 14228111444)) (node (node (lf 31339370061861) (lf 1130507969201946632) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933972254741) (lf 6051252713483388846100) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 1116978477951549468))) (node (node (node (lf 106507) (lf 8412679162496524402732) (lf 106507) (lf 106507)) (node (lf 1387139475112869924) (lf 1130511269750145062) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6913040483) (lf 765702103586127908) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 963880277863219272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 6124994647185017716744) (lf 34638576148527) (lf 34638576148527)) (node (lf 1630361895557480490) (lf 855785091652632632) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 117659287601196)) (node (node (lf 11476983971) (lf 1080981566769725526) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 6124985642184786214924) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 15704342624)) (node (node (lf 90068884478223274941366282) (lf 1130500272888872972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 6789149498030877360148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785) (lf 819754091852234792)))) (node (node (node (node (lf 1335429) (lf 116556688949288) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1130496975025029142) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348809) (lf 6125057705276382412822) (lf 53332287348809) (lf 53332287348809)) (lf 3424565)) (node (node (lf 1140957193) (lf 954862083492184116) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 138000521216048) (lf 105015777091751) (lf 105015777091751)) (node (lf 1603338648727093284) (lf 7010555472807673069606) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539315)) (node (node (lf 119859250946194) (lf 1080973870188331080) (lf 119859250946194) (lf 119859250946194)) (node (lf 1597507) (lf 6494001586253917896712) (lf 1597507) (lf 1597507)) (node (lf 13503584176538450182190) (lf 118754235842630) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 125356540198966)) (node (node (lf 810742502000967812) (lf 126452293746784) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 182524098199620) (lf 6125039685380314759180) (lf 182524098199620) (lf 182524098199620)) (lf 8523604031) (lf 1026906483658653724))) (node (node (node (lf 9463472261) (lf 1053968763756265512) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 137999044657178) (lf 7449485359) (lf 7449485359)) (node (lf 136354006204616) (lf 6051252716781923729434) (lf 136354006204616) (lf 136354006204616)) (lf 3195205)) (node (node (lf 14161207443) (lf 918834385984782390) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 16845094982) (lf 12416639157) (lf 12416639157)) (node (lf 15503999142) (lf 882796791127900198) (lf 15503999142) (lf 15503999142)) (lf 94568469331996)) (node (node (lf 6936696433977169445004) (lf 963886876946251860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907571876035) (lf 7969786148149640167432) (lf 125907571876035) (lf 125907571876035)) (lf 2056439) (lf 117661435084876)) (node (node (lf 15436529831) (lf 1117021358905032810) (lf 15436529831) (lf 15436529831)) (node (lf 5839167571) (lf 882782499758440460) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 7896044218846057807900))) (node (node (node (lf 40134926016521) (lf 7822257251347178405932) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959873587) (lf 1130500274499485732) (lf 3959873587) (lf 3959873587)) (node (lf 14832738461) (lf 747685506053357600) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 117110136283269) (lf 8412679170193105797178) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 630578721601978376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738633) (lf 828755797306966058) (lf 66527500738633) (lf 66527500738633)) (lf 14362001448)) (node (node (lf 53328528777233) (lf 8412697199984778100822) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 74773099495432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121147447) (lf 126458199326806)) (node (node (lf 57728185999397) (lf 1130522262853320712) (lf 57728185999397) (lf 57728185999397)) (node (lf 1531272257522401300) (lf 7969714097152671875092) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326223) (lf 900814488306286632))) (node (node (node (lf 1155085) (lf 9150566939844758159404) (lf 1155085) (lf 1155085)) (node (lf 1387139475112755220) (lf 137999850127398) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15504023779) (lf 828752498369429540) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 14362787991) (lf 8486484168583169130568) (lf 14362787991) (lf 14362787991)) (node (lf 11732696719070564040734) (lf 7969669054559328321544) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906726117) (lf 101160036384824) (lf 15906726117) (lf 15906726117)) (lf 128654404042796)) (node (node (lf 15235113123) (lf 1117012562409160794) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 7010429357724455305228) (lf 57730333745221) (lf 57730333745221)) (lf 136905708437720) (lf 126459138850916)) (node (node (lf 102266125508770) (lf 137998105296908) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232775720983) (lf 747678908983590932) (lf 52232775720983) (lf 52232775720983)) (lf 3178789) (lf 1026920777309929512)))) (node (node (node (node (lf 1597603) (lf 1035947767908483112) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 137998776188950) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 6789149499130388987926) (lf 66526963769429) (lf 66526963769429)) (lf 3359031)) (node (node (lf 3288473609) (lf 963869282746941492) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 138001057890360) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099004218327990436) (lf 792724800862027814) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847)) (node (node (lf 15944730714125) (lf 963882476886474828) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 747672309632122888) (lf 14161584323) (lf 14161584323)) (node (lf 16175169712) (lf 118754235891800) (lf 16175169712) (lf 16175169712)) (lf 12214845494)) (node (node (lf 1026919682631049348) (lf 1117024657037197408) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13758931085) (lf 7969732107153134878732) (lf 13758931085) (lf 13758931085)) (lf 1040481) (lf 8043555121041219354652))) (node (node (node (lf 10000375941) (lf 128651317035048) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1130493677161185312) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 7969714100451206758426) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260743)) (node (node (lf 1220629) (lf 954863185017077814) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 16845176906) (lf 34638576115739) (lf 34638576115739)) (node (lf 62129454243941) (lf 91265773912102) (lf 62129454243941) (lf 62129454243941)) (lf 117658213859356)) (node (node (lf 8117414157133615890572) (lf 1053958868151566420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 7231952413996934955016) (lf 117111747322053) (lf 117111747322053)) (lf 2056419) (lf 13691240524)) (node (node (lf 22542605918217) (lf 1130485978969063432) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 675621314274443284) (lf 14698586323) (lf 14698586323)) (lf 3293449) (lf 963856088607408156))) (node (node (node (lf 9740205152082650513412) (lf 8855355984270085161004) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 137999715745828) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701911) (lf 6494001601647080685604) (lf 69825498701911) (lf 69825498701911)) (lf 3178841)) (node (node (lf 954862087049461892) (lf 981886981804605498) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107357) (lf 6124985639985762959368) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642281) (lf 828759095439196208) (lf 66528037642281) (lf 66528037642281)) (lf 15435874344)) (node (node (lf 1335331) (lf 981902374967394390) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 972852292611670024) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7986667575) (lf 14362329174)) (node (node (lf 57727649128457) (lf 1103463281961631756) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330785989) (lf 6789140490831622602772) (lf 121510330785989) (lf 121510330785989)) (lf 3211543) (lf 981879282806915112))) (node (node (node (lf 81000834017446539126980612) (lf 8855473077860397006892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 1130504672948715562) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15772475619) (lf 7969876235535350530084) (lf 15772475619) (lf 15772475619)) (lf 3457383)) (node (node (lf 50031738724379) (lf 1080973869248675912) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819341473) (lf 693629116385280008) (lf 12819341473) (lf 12819341473)) (node (lf 16175177933) (lf 101161378594872) (lf 16175177933) (lf 16175177933)) (lf 117659824472116)) (node (node (lf 29140078370853) (lf 8855473103149164445786) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 7969660049559096819724) (lf 14564270277) (lf 14564270277)) (lf 2056427) (lf 128658296356966)) (node (node (lf 128655344099490) (lf 1130488178797658132) (lf 128655344099490) (lf 128655344099490)) (node (lf 52232641372183) (lf 7969786154746709934100) (lf 52232641372183) (lf 52232641372183)) (lf 3309863) (lf 1035930175722176552))))) (node (node (node (node (node (lf 286731) (lf 1035937872303685672) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 1130507970007253012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108004270019068054) (lf 855765300040679444) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309867)) (node (node (lf 112161729912964) (lf 1080958477025542188) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638441930791) (lf 138000118562858) (lf 34638441930791) (lf 34638441930791)) (node (lf 8634112179769926238370) (lf 90166262317092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 9150611991234194735176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685090977) (lf 6789140484234552836104) (lf 12685090977) (lf 12685090977)) (node (lf 8855504637150434525356) (lf 972885277557702724) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 131953475846196)) (node (node (lf 99517413499043) (lf 1117012562812010586) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 6051225687487578062860) (lf 50032947060803) (lf 50032947060803)) (lf 2056381) (lf 136355548954736))) (node (node (node (lf 2483101701) (lf 128649974775848) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1130493676758532122) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441764553) (lf 828744801116946454) (lf 119311441764553) (lf 119311441764553)) (lf 3359035)) (node (node (lf 1812127763) (lf 98964503003188) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 138001460543550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029942616103) (lf 828753595867791398) (lf 61029942616103) (lf 61029942616103)) (lf 786443)) (node (node (lf 86322065875085) (lf 112158642536524) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 747672312316477448) (lf 46734412161093) (lf 46734412161093)) (lf 679987) (lf 116561655005256)) (node (node (lf 88859811084653856798556166) (lf 1035953267077333092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097415308) (lf 747674510937079820) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3187075) (lf 810733701276532764))) (node (node (node (lf 13221798021) (lf 6862999537914772619308) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 1130507970812559392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1126020867820241050) (lf 828746998529589274) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244363)) (node (node (lf 10182981046450943836164) (lf 100064014630966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 16845226088) (lf 105015911276715) (lf 105015911276715)) (node (lf 62129454243881) (lf 972868785957175334) (lf 62129454243881) (lf 62129454243881)) (lf 131951865233436)) (node (node (lf 2080595991) (lf 8855473099850629562452) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 828737105609293832) (lf 125908377247941) (lf 125908377247941)) (lf 1728691) (lf 128657088397396)) (node (node (lf 31338833174537) (lf 1130496974085505032) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 693635711173345300) (lf 14430134419) (lf 14430134419)) (lf 3260685) (lf 1116978477548699676))) (node (node (node (lf 13422895236) (lf 8855392013067104190508) (lf 13422895236) (lf 13422895236)) (node (lf 6863008549520194945170) (lf 1103483074916057126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690018337) (lf 747687705076613156) (lf 53332690018337) (lf 53332690018337)) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 954873078608461896) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685058205) (lf 666607517949919240) (lf 12685058205) (lf 12685058205)) (node (lf 61030076604459) (lf 972874283515314224) (lf 61030076604459) (lf 61030076604459)) (lf 98967589650476)) (node (node (lf 11476967587) (lf 117656200675414) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 5682263784414951669772) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 14630764634)) (node (node (lf 58826892337187) (lf 1130493675819008012) (lf 58826892337187) (lf 58826892337187)) (node (lf 9003002018649834406084) (lf 738671709057744916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195163) (lf 1080958476085461032)))) (node (node (node (node (lf 548899) (lf 963886874261880872) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 1130491477466808342) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 81370840547348) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 385041) (lf 900818889976905780) (lf 385041) (lf 385041)) (node (lf 93696104730989123407855654) (lf 1130507971886301232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1603338648727339044) (lf 6789167522324991524902) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424627)) (node (node (lf 119857237680274) (lf 1035937873914544200) (lf 119857237680274) (lf 119857237680274)) (node (lf 104466222612640) (lf 738665112659066888) (lf 104466222612640) (lf 104466222612640)) (node (lf 69826438324327) (lf 972885278631592004) (lf 69826438324327) (lf 69826438324327)) (lf 117659958689846)) (node (node (lf 125906229502117) (lf 125352782102624) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519691862294538) (lf 693631313126834188) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1126034063100707004) (lf 810733698323644444))) (node (node (node (lf 4630618117) (lf 1080989262411497512) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1130504671874973722) (lf 3288719403) (lf 3288719403)) (node (lf 119311374647496) (lf 855766399552307222) (lf 119311374647496) (lf 119311374647496)) (lf 3350935)) (node (node (lf 14161191059) (lf 7822257256844736544822) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 138001460871230) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798886) (lf 828753598283710502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1053962166686400519)) (node (node (lf 103914654638221) (lf 1117004866230616140) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 6789194527430081380360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007267) (lf 131954818023496)) (node (node (lf 12215181474) (lf 1117018060370149476) (lf 12215181474) (lf 12215181474)) (node (lf 16174915785) (lf 792710507210866700) (lf 16174915785) (lf 16174915785)) (lf 3318163) (lf 7822239228152575868956))) (node (node (node (lf 581639) (lf 819749696624312364) (lf 581639) (lf 581639)) (node (lf 16107577516) (lf 137999447605280) (lf 16107577516) (lf 16107577516)) (node (lf 14832853149) (lf 7969732118148251156512) (lf 14832853149) (lf 14832853149)) (lf 3457357)) (node (node (lf 99516339626117) (lf 1080963974583681078) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 6124949611188743929864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 7969786166841337839658) (lf 66528037642341) (lf 66528037642341)) (lf 12080021544)) (node (node (lf 6375596055) (lf 1080980467258097748) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 882780300064096264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007253) (lf 119861129461846)) (node (node (lf 26940786647049) (lf 1130511267736879112) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522516036) (lf 6125039689778361270292) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303) (lf 810742494416699432))) (node (node (node (lf 221195) (lf 8486466138791496826924) (lf 221195) (lf 221195)) (node (lf 1387139475112869908) (lf 137999849930790) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7181475939) (lf 792723699068698660) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 12215050386) (lf 9150548940839411433544) (lf 12215050386) (lf 12215050386)) (node (lf 69823216705591) (lf 6493929528659879837704) (lf 69823216705591) (lf 69823216705591)) (node (lf 137454793089250) (lf 882806687000985656) (lf 137454793089250) (lf 137454793089250)) (lf 11543511084)) (node (node (lf 12013854883) (lf 1026940568519573594) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 6272559594774731063308) (lf 57730333745223) (lf 57730333745223)) (lf 8121032793) (lf 16107044960)) (node (node (lf 90068884532267569981440010) (lf 1130504670935449612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834291348) (lf 747678906701889556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211553) (lf 900818886352863272)))) (node (node (node (node (lf 1597573) (lf 117654187327528) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 1130500273559961622) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769431) (lf 6493992586751244533782) (lf 66526963769431) (lf 66526963769431)) (lf 3473717)) (node (node (lf 2214731789) (lf 8412670159695316156468) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 138000521297968) (lf 105015777091735) (lf 105015777091735)) (node (lf 130307497435301) (lf 792724798580326438) (lf 130307497435301) (lf 130307497435301)) (lf 3252619)) (node (node (lf 1286173) (lf 1117002667207360584) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 6789149491433807593480) (lf 4765294659) (lf 4765294659)) (node (lf 1974385) (lf 6980091974) (lf 1974385) (lf 1974385)) (lf 126456051843126)) (node (node (lf 1026919682631049378) (lf 1080992560946430048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1495237412451287052) (lf 6789122472035066576908) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826438225983) (lf 6641602571436743295004))) (node (node (node (lf 10000343173) (lf 1117019159478976552) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 137999044821018) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 6125039693076896153626) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 12013756563) (lf 8855355989767643299894) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 16845176902) (lf 136901614297269) (lf 136901614297269)) (node (lf 135255434215590) (lf 7969876236634862157862) (lf 135255434215590) (lf 135255434215590)) (lf 100066027552796)) (node (node (lf 8117414157133615939732) (lf 981901273442500692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747289283) (lf 792708307516522504) (lf 117111747289283) (lf 117111747289283)) (lf 2023651) (lf 13690994764)) (node (node (lf 126456052375714) (lf 1117024657439916144) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107603027) (lf 972854492306014220) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 8043618171436002656284))) (node (node (node (lf 9740061023700435124228) (lf 8412553061706957799468) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282405043) (lf 1130504672546062372) (lf 12282405043) (lf 12282405043)) (node (lf 995415378645057692) (lf 87967910150176) (lf 995415378645057692) (lf 995415378645057692)) (lf 3490133)) (node (node (lf 810733704834072708) (lf 8855401027962940342330) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548475) (lf 5682263782215928414216) (lf 1548475) (lf 1548475)) (node (lf 66527500738601) (lf 972870983906574378) (lf 66527500738601) (lf 66527500738601)) (lf 14630469672)) (node (node (lf 1297054836638056464) (lf 8486484176279750525014) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8412670172895966150788) (lf 74773770584072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523800631) (lf 128657222615126)) (node (node (lf 57727112224777) (lf 137997836861448) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510599237843) (lf 6125057704176870785044) (lf 121510599237843) (lf 121510599237843)) (lf 3178773) (lf 918828887084204072))) (node (node (node (lf 42334217805837) (lf 1026915279752134700) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 137999850209318) (lf 101716973740197) (lf 101716973740197)) (node (lf 15772459235) (lf 7969849213937586257956) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 1269787) (lf 981894678385999944) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 675614717875765256) (lf 12819325111) (lf 12819325111)) (node (lf 15906726093) (lf 101161378562104) (lf 15906726093) (lf 15906726093)) (lf 11543756844)) (node (node (lf 8338730055520019054755) (lf 119855223930970) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 7231790286609372577804) (lf 48933166948361) (lf 48933166948361)) (lf 136905708437688) (lf 128658162139236)) (node (node (lf 128654404575394) (lf 137998105378828) (lf 128654404575394) (lf 128654404575394)) (node (lf 48934106488855) (lf 6494019607249497178132) (lf 48934106488855) (lf 48934106488855)) (lf 3162407) (lf 1116992771199516712)))) (node (node (node (node (lf 106663500726404) (lf 1053962166686400552) (lf 106663500726404) (lf 106663500726404)) (node (lf 103915460010125) (lf 137998776221718) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426865737) (lf 747680006213517334) (lf 66526426865737) (lf 66526426865737)) (lf 3408183)) (node (node (lf 3288604689) (lf 963869284760207412) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 138001057923128) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003074083391570215076) (lf 792724801264680998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479)) (node (node (lf 18143888187405) (lf 963882478899740748) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 747672309900558344) (lf 15235326147) (lf 15235326147)) (node (lf 974931) (lf 118754638626904) (lf 974931) (lf 974931)) (lf 119859250413626)) (node (node (lf 1368103) (lf 131949851967584) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 738667311682322444) (lf 14832738445) (lf 14832738445)) (lf 991345) (lf 8412490002516081475612))) (node (node (node (lf 11074117765) (lf 1117024657037197352) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1130494776672829472) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 7969732114849716273178) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293511)) (node (node (lf 46732801122323) (lf 963870382258569270) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 16845226058) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500755045) (lf 91266445000742) (lf 66527500755045) (lf 66527500755045)) (lf 119857237147676)) (node (node (lf 2214846491) (lf 1080980466318442580) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 828737102924939272) (lf 125907840344261) (lf 125907840344261)) (lf 2056403) (lf 117661971955796)) (node (node (lf 57727112241189) (lf 1130488177992351752) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916739) (lf 6051225691885624573972) (lf 14295916739) (lf 14295916739)) (lf 3326217) (lf 8855401011470265925660))) (node (node (node (lf 9740205152083120300038) (lf 9150503889449974857772) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550856883) (lf 137999715909668) (lf 12550856883) (lf 12550856883)) (node (lf 69825364451415) (lf 6789149506826970382372) (lf 69825364451415) (lf 69825364451415)) (lf 3342681)) (node (node (lf 954862087519248516) (lf 8634112156672061128762) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548469) (lf 6272559592575707807752) (lf 1548469) (lf 1548469)) (node (lf 62129453998121) (lf 855780693203468336) (lf 62129453998121) (lf 62129453998121)) (lf 15704342568)) (node (node (lf 2617548835) (lf 1026938369496318038) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 972852293282758664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712130791) (lf 14630518874)) (node (node (lf 57728185999369) (lf 1130484879725854732) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510599237829) (lf 7010501419716539875348) (lf 121510599237829) (lf 121510599237829)) (lf 3227927) (lf 94564442800168))) (node (node (node (lf 81000834017453136196747268) (lf 9150620983040286703660) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424759956) (lf 1130507971483648042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15504007363) (lf 882795693226885156) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 50031738740763) (lf 1117002666804510792) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308721) (lf 6789122469836043321352) (lf 12819308721) (lf 12819308721)) (node (lf 16175177901) (lf 101162049683512) (lf 16175177901) (lf 16175177901)) (lf 12080382004)) (node (node (lf 55528357437477) (lf 1035947769519194202) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 666609716973174796) (lf 13490495625) (lf 13490495625)) (lf 2056411) (lf 131956831289446)) (node (node (lf 1417261) (lf 1130491477332590612) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 792714905257377812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408169) (lf 1053944574500093992))))))
set_option maxRecDepth 524288 in
private def p20859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160417c819d03fe365c07c8a6104222a2c0b0860305fe2a946bc8285053a288c0258303149e22146b280e70bb6169c2fa8d870bba16ac2d480711b4200cc0138d6b156136860088abf06362ae26c3c021007a06141358a0a9af303e417f8aa514c2365c0e98d788c0703e45308d9714f2180c0de8d788c0703e45308a7902be01340ce81ff0b02180c0468091110a293c1818a991b320be2301c0f914c229e40af804d1b2e06742c08603153208445458071046e361c17c82851b3f35b40d24d8b8b9e024a6c3cd970c062a641818a4f013635e66b889da8c0703e453c819d03fe161c2c185810afa150429f8535048608940fe801500321f6c51d806f0b4a027c04e8a4f13b60c0460482f9054a100c07845a5846201344374153835e0a1407340f99b2e067410c8a99042a2a2c117807103fe16040a981171b2228ec6bc80f905f20a745118d8b0096051c4ed809d10dd03e66cb819d04322a646c589db013a08545458a7902c601346bc8153022e364451d803f010a08bc03881ff048e182c2d3839d0b4a180c5588abf03d600a418c80f9002135ee6bd85f69af3365c0ce8219153200fc6c38a79038635e26c3cd97033a086454c8165035e0a5455281d91b16276a0a9cd9702a6293c6ce8a3b1b1e0a140ce82191532362c4ed809d00920854545822f00e207fc1808aa503b2361c2d385f710de21fc0a38a79053a288a6cec1231b21361e0ec809d1b0d366e01280569b17362c6cb4d99850a35026c3c60b048d35061238d410349054e0a98d97033a086454c82151516161c6c383129b2f06746ca8303149e27e40ff8d97022e046c6c88a3a9b2f025c442806d02ae17bc2d585c300f200840118d789b2b161c2c185810afa08a46c6c22d10b3059c0fe419d8fba2a2c42c83031532067410189f90402298401f8083024628ec08b819d0fba2a2c42c83031532080c4fc820114c200fc04180871b1a2afc21c8ac48c6f1a6c31b4d8d9b1a2afa6c9c69d0b99363654c820313f204ac50580a500e20e441ce8ac51562052c18c8103071617a4342864890b3293c42c87dd1516363c6c6829d14f208dc0268a4f110a01c46c28a4f012e026c4fc89db006a021c1d480629b1b36346c78285149e22142c38a2300960c4c6b280e70bb6169c2f6885902ae025c04d89f913b600d4032824f075e021a42cc1171b22216451d4d918b0215fc0884d8f8b020be26c6c3011b1a0bfc54c4d8d8fba2a2c0ce820114c2080c4fc803f149e361c08b80829b0f08bc038858105f20a546c38a789b1700fc0304d89815203ba6c3c09f110a01346c2c1570bda360e2d385cb0125360604e8d7f81ce015c2ed8d7b8d3616d21c0c69d0bb106762c08d7b033a0ad417c419d9af60bfc54c819d070216040cb8a61037229e46bec29505f135ee0ce8381154a35ec0cb8a6103aa2b1a6bdcaa5033a0e042c385410a5a09f413f80430332059453c81c71af301844ed4d77807201826bac6a10d15359605080a71ac935ce2d785fc9ae300d40304d6f852e03ba6b6c5fd012616bc2e94ac18b0215fc43a47dd8b0215f40fc419d8afe1f743f587df08b62b120cbc197002a0672442c5810afe04fc0a08a3b10ea288a43fc163034921d6058811490df091c049885f8c161a6c2e54859822e046408d8a0b13f21fa601e808287030e0442c89db0d9a217c55282ff1532070c0e787e890b32164030485f83a6071c3f4ca6114f2101e0b281ae8703160c29e852d080e1fa44ed885900ce0e0424c47e98fd214d42968ac70aee0a5453c81cb0d99216e1f180dc90b3160c29e852d007200ec24f47e9880e160c29e852d09321fa442c837d0b32216a42ccac709c21b323f4c53d0a5a160c24d8499008e2b1c29a885f10b21fa469984cd13b621fc0ef84b3052a2a9242fc57f10ea15f4442833f10bd101e2c1853d0a6a14b4560840710de126c24c8575158e011c42c837b1ad734cc4ed4d69802e00740ca4d67807634ca6b2c7db147521be2c1857f0afa14f429a852d093215d419f888510ea217e42f8389157d101e5608407052e35923edc5810afe0452203cd67158214fc29e853514462b1c25984070fb60fd456247db90de132c3ed4d6795820a546b2caa50ae22b1a19ec54f067a11441f34d5b9ab6189a0b8c16f02e215226b1c54b085a15d2309c69f0c2535862a88d6087ff15641ad83fe9ac3095c13f4d5f8ac6152c15c857882d705ac00f4d5d807e066230ec6a10c39356e35086109ab30edc1e8468f8d1e14a2329c6990ca519862a585768b6716cc330843a9aaf19446aac6a10cc1354e2a585749aa314a433186990d1d185634c86149a5b0ee421e452f8a7a14bc6964d4f85c6163a6a6c54d093216241f34d4b876a0f3a6a4c01300360d420b4c16902ce34fa6a3cd3f1a8b059c0fb4d4381ae00640cd4249849235062fb869b0c150b4e2c082db05a534fe2c082d29a7b0b842c74d3b8c7a34e634285e098170b6412c827c82d705a40b5854898130e0c0314bbd98162ef41fb8c089a6f0e04031457b81520362204c54b0af510162048539080934d64e9843913ad34ce1bf80629a63064c0c5801e9a5f1154174858e8a6314fc2988d2d85c634ae22a858e8ce31a7c3384d298712110205cc0b9021d349e2a18539035e12da692c3bf0782007a0dbc16d036d348e22c83b90875) (ReplayFast.packedGroup 6 0x1a8e6d78d7d13d516b603085a4835b16943f3802d0a6a14f425d80330b06018401a80391b2a147455b8da70359169601987e71b4216b404f85a5138e01c43f181c513b116962c0857d03f207f40ff8d95042a00646d887db0b4a01bc4df45ad83861a8c0e1809f009a08d42be80930b96173c2d385ad0b6a17e402b86e50dbe000c28781a68fc7013411a80930b9e16b42fc85cb0b4e182c2be88350b4a128c3f18dbe9b431f9c0198dab060236844e081c31496013411a80730126172c2e785a70b5a182c2fc8dc11482370e2c0857d03f207fc2d24dc1809a08d42be84e7106a36fe41e850d049536f6026887f035212ac5414dbb8d2e17e26dcc0e7142936de04e80991371369e6d38a5c9b6b14f429a8db3896606726d8c1b90386270a6d7c2070406294a6d5c30100c2161c2c28013006a00e401b87db1b2a279409c8a3d13fe289408e820703721e326d1c5f10b731a5c2dc4a13809a070c6cd47e78b021f9c14bc29705f11f9e01687e71b56284c6d181411b5d1f9e2c0857d00de01c451487e714c5368e0168a13009600cc11a80930b9e16b42ef8da29b5f0c0451f4da39b46012c0748a7507fa29ba6d6c04b0126361c0764dab813a02644e28d7113d1368e05080a71b4536a63508626956f129c2558ab69b4f07fc10087dd1509368e3ed8a289b43027c04e89c09b0305040a38a249afb08044f34d758b02150429a8301054a0be26b5ca7109562aca2e1c69d0b853596142887e9a6714a46ba866e951b16444c14a43807e020a440c69d0c0921ee6c085f8849329c44e98835013a09220d6c57d10f6220428581ac942304fc08d8a05812601ec4fbc5cb0d3617024f7c035010516c62c38585006a00dc09d45af8c82024c2d885d4800b17dc2fe85a70b5e16d431f800493c3024c2e585cf0b4e16b42da863b000b001402d48878d2e18ea441c5fd0cd618fa43ec15d03f920d60b181a68ffb0c6c1fe83648fcf1f6c3e7c01903f916ae6ce8a42835b15f443e88830a1e221a016c1ad1b2a1f7401985870b0215042968d7d005a29ec4f58a7d046a01b404c8d6505f20a1414e8a150c1a1f9c6d087db1b2204842d58013003209fc103819514a5183605080a70fb628aa016cd7d0b0e00b41894315814e1f3a016c315006608ec03881ad1afa36542c082f9050a0a7401689ef13c2183410089e702ca160c29e852d13ea053c3fe89b9007234cc24c81988ffb012c04e81d90126172c2e785a70b5a16d42ef87e580ae0004073460d8c1a15f43f284e713e518360ed89f6805b160c2be8203005a183450c8801039a35dc508402d840608ec038802d013208ec03880a7028e1f9e02587ce805b161c2a0852d0fce28bc3ed8d910242004c00c811704fe01840ca802d14ad1f9e2d587e703b235ac4df8a27007220d23f3c5830afa18363f287eb0a1614743f345ab8b0e150429687db1b2204840098019022e09fc0308195005a270c0ec86cc805b026401687fd00f2091c2e1869d0c190c56019823b00e206b46be8d950b0e16042a0852d13da359417c8285053a285c54a8a05040a16ac52a8a2d02ca1f6c6c8812100260c52502ca17151a08ec03885870a8214b454a85ab145a1f6c6c881210026006413f8061032a272452a81d30d9916ae0a7804b014e368c2ef85ab0b5a04742e78a05012602544e48da5806e01826d1c14f0096039a2d5c5dd0b56179c0818439152535f62c08d7c8f9f1f3c0494d978d2e177a6c3c5df1b031a5c2e747cf8ba234e407341ad8f9e06b26bcc53d0a6a12c241aca2f145a076403089be900328640ec89bc8fd31fa451b814f14191fa60a3814b14410016002835e8f9f0594311c53d0a6a12c40d8432180de01c4515431584fe06520d6c0f90066161c2c185810a8214fc2968225035a0be41428295053a09f41898d9d10021fa405d8835062a1f3c311826b14fa28645468a2f04760c82311c5410a7e02ec50289fb13fa08d4190c14700de14fc29e804b014e21bc04e8d790c460c844e54d798a7e14f44dd8321806a021c00f839d06410c565138d97062920d62c38583044a0c4c3f48da31b0e35e41d580871b02284451380a7106936061008a2b142a29f46c08a029b47365c6d08201145a051c50b4da19456051c50a4d979422051c5134d798b0e160c11283130fd21504296827d1b0e35e4513831580de0c526c3ca2d14aa285c5468a051b03029c31147e982561fa2311c04b04d60acc07385db0c4535e61008a2b142a29f402580a71af2020c01080351b02271a6bcc57d0256280c13587050e0e142c38443158b0e160c11285410a7e29545088a2714a6012c0538835010e020c1c8812b0176007c18a80e714ba177427385ab0c8a0e3241ac04b004200d46c089c28bb71a6c2ed48018b020be414a8835006a20026b5ca2f039a28b26b2c58706252a961fe80ec90770a540d741ad802a20d40d645e98d0a17a241ac58105f20a5403088018ffa295452b81d913851ff63fe89c903a62a323fec1cf039a272a0d6c0150b0e160c07c8225006615042968d8f052a06b413e819d0ffa1f8c5298a7d01060c4c0958a0304d61b3a3fec0150afa20d441e850d10760eac04347e38b0207a4400850f0ff906762be87e50fd6143c3f140f98b0215f444240338b0e160c2c0857d033a03e43018033044a22160b681fc8067)) (q (ReplayFast.packedGroup 6 0x160403e8aab01f62a1c11d84e701fe29d417c8285053a1fa418a8dc881ff0bcc56280fb150e08ec03780f70afa16040f78a95038620f43f180ff0ffd07be03780490b020c0c17c8a4d050a0bfc09f8d9f154103ee03780490afa160407c87dd14ea07f417c81ff047e05740b3828514be06f40d285fd0bee19ac34d85d30c16024c123813f152a0c0c526407d85e62b1403e80f911c62a1a03ec2f3158a01bc0a480490482024c2e6869d0c0a29d403e8a8709ce0afc0b181ee80fb0bcc53a8ac500de05240248241012601f454a81c30a32090442f407d8b9a1a742d485cb0d361704179806f009215f42c08dab03f207f44fa81ff02ba008c03e8079070e03ec0084a77894a29da306c033155d0a5e2fc85df047e160417c82851b7a18340e38a15052e29f254fc04914f22ae454c8ab1038600a41b6805a80fb008c03e48e1813602746e78a4a85e710e455f8dd1150a08ec0a5806f00920bcc049809b013a292c549830315520afc2cb8ab30b0235e455e84a511c10bce21c8abf1ba22a1411d814b009216042e786970bbe17e41798a9f15510bce2e886850c5a0bca6b5cabf0a7a14d42c08d6a9ba310e46e9809d012a2a4c6d589f29ad712ec6b588e0953f0be41428a9f1ba229c254fc04910fe071c0e18a9f05fe2a4a179cabf057e052c11d82f29ba710e455f814b00de01242be858101f207f4538801902ba059c11f8a5d012606f42e786970bf2069414280ef05f237241468aa89ba30a7451c8dc893db027404a89ec9b9f0c0c5494d9f82c6071c6cf4dcd958a0ff45114a8d951a2aa26e5c5970ecd17562ea809291c70afc2be858111c537265108439143d371e11c8dc685e7165c1794dc794fe08ec5574db187fa03a2310c3210afe16046d888dd020e029c3104db19b620afc50a8a870b2e0ff42324dc58c52169c51d4dc193e627e421c87c589ce0e3a2f1c57f0b2e10e43e242398472178a6dfc285035d238e273859311c5278602489e09b6b295c1198a7e90bf024c42f824a847b08f411f824114d508f653c823d155d36ce2bf8a7f150a165c21c897e9adb35b40d34a8d89ce2a3254bc1cb152d0bc615f82f09b2716e43074d7f95162a6c5304a57847208bc547487b804600944f48a5714011f96024802906f201622f1c241151516f602485bd0cd617f40d2800b000635fa2dec0490b7a178c3f241a990f606a251eca41153628f252ac0110126364c2d446078cd6181a42cc57d0b02295442c8a7a9b6336c451d4a9b82ce2a6a6d8c2bf151536be0b382288c8318bc3204dab8afa160410881f893ef27dc0494da38b9a024a2ecc5d9018934d619a8d30953715f42c0820f03f5290e6d181569077059441d45c58b72171251cc0a701cd28be15f81ea93fb0ee422c843c904f11644c747e780e207aa391c1fd045518a608886290e451e0e024809b0282055c0738d970be11c8e29a852d0afa1e142cc878285630ac44fe87231b4a26fa391c7e7145a1c8c41347e7856227f46d28827137e1f9c17f8a2e8fcf04442a085350afa1f9c15182b90e091f9e41387e70222209c14c8a2f945e077c51c45c98c0e19ac2e449a98432290a454c30314591f9e51481cb14710ac608882b10c530ae431447059a6a1e12158c111017a1f9c413852d0a6a15f4517870505621e0e2bb87828e0b15f438247e78b0e14b42a082b504fd188651085971445180630b86890c010b0e09e811282230b0c31081108e47077451c46218afa1c641778784858716042be8722822315f42c087230afa1c642c3852d0afe15042c081111b1e28c454d8621022a02ac13f41118b020be43f382c3146226a4547830b0afe160408a81110b0e161400c8013015622a40ca49a98b0e15fc2c1857d0b02090c18881151b3a0064009819503fa08a2454c21902791f9e15d86299b4e15f469a46278fce2992161c8270b0e14b42a082c304fa0a043138ab705fe289c51681d11471189e2a085870a5a0a0455b8a3085870b0c310c8270afa0aac38242c39b4e155c12a88270a5a14f42c1857d0b3222a416186270c521a8434c86110c4209b41478181037e06e46d5849b135136ae29685350aee2ab417f8a969153369c2ab8255104e14f429a857d058618a434c8621051e067c0d184b31151369e2be8784904f15f4413883c9437174c0494a0d94622b0450d49fb941a2adc4fd4a1994322b0451748278b3a209a6d0c25304dd3606129826c9a6b16643c14a578afe16040558127022517662ec869d0b6d07361218033005a07346da45a79456139c51a41cd848600b40e68243005a169c53481b90386295c6bb89ca839b07040e681d914a235dc4e244619a6a26fa07fc0ff08c228da552c22f0462298a306c04b150e2a0c306814f1549169e2d382430fcd35f60e78a50956f02ac3ed49ff93fe2adc4ef811913c52ade08f811b13f927fe4ff8a25023a27922d6c27b0329169e0ce85a70b5a1f6c52cc01300c1279e5258141143d16b60308013060235bc2d245a7833a00cc0cf853d0a6a160418082970b4a1f6c00c801305f20ad40ca8db11b6516966c08a0d027e283a14bc581052d06b6520813f028228ac5608a14833b090c01987e7009a08d4016853d0a6a368404f85a5035a01cc04985cb0b4e170425d85ad004200d401c803b1b2a1f74351819d0372279c52c839300f9) (q (ReplayFast.packedGroup 6 0x1f42bf857d020a18345468aaa835329ac306857f0a7a14d42be84bb154e0616255897a820b0414083c07d01f602742bf8107151e2a6453d8a9501f2165c532882101f6027454b410780fa03ec04a857f0a3217d408380f91b962a1a083c0fb012a17f428c807d0afe14f429a84bb0fc612ac4bf81070b2e0dcc56141078afe15f44bd897f11ea142c1d68958820b0afc03e857f0b021c7a07dc1a900fa217c0828033005a16f407d8627009201442bf857d0b021fec410881f0a1e07a4273850b049103ee08281a9005a16f4019806f0092041c049814b01f5041e082858105f20a1442f81a9005a16f401985cf0d2e041c148818514dd0a4602481c30b49041e14b8a62820b01f428980f90b2a0a4431d806f0092217c0d4851301f236d404985cd0d3a191403e8577052218ec037804910be06a428980f91b6a024c2e6869d0c8a18142f3807d057e041c082800d0016029408b81eb03fe080c10085810afe01f415f88dd00de237c6e085970106282c0218a608523144c07c807d0b2a144c07c8a7f151618ec037804910be06a46da80930ba21a14334862d0b9a1a7432285e70b961a6c305819f00fa03dc2bf857d0b02188446f8a8501c211942cb83fb07f223744c18463057a1394294868d0b461a7c12582f50c3e07641484513906a236c03e851291b720d455381a900fa160c46d8a7912fa29d246dc63b047a236c41a8a8291b7217c2be8581130120d631d806f009208f404985cf0d2e17e42e6869d0c0a179c2e5869b0b6a217c50088db057e29ac30681c3095620d246dc5350a7a12ec0d4807d00de15fc2be858111b62374083810511b2002c05281170a1e07ac5058a9f03fe080c022808313f1280631d806f009208f4049885f1402298c0c2c185063629c2500c5350a7a12ec31d806f009208f404985cd0d3a191442f857d0b0228044c0c98103f1280654588df095636ca4c0c1ff1301217e0d4807d10be2166548802d14ca2a642bf853d0a6a15f425584bb12f620740de885909ce2a4a42fc1a910be2a424bec5970a3a15fc2be89830a7a14d44c28509096625fa42fc1a9151e052403780491532090404985cd0d3a191403e897d01f229ec42f88de8c4f07640e1862714d12606037886f8092070c437497d8a6a14f425d857f151e299454c8a9512bb165c255897e92b315fc2be89851302143c4be485f951e0c5454c45bd847a16f430145a58afa16040fe81f902ba07fc6a041ef954a08dc53241a9835207bc0a485a5060618ea0f7c1a901f216040f7895905f20a1414e806f00922a0c55c823b0126173c34b85df10bd25660f781a901f201f42caca830a272ae45538ab5062b15fc2c082bf0b2e23720f7c3150352160417c829d050a03e403e80330b2a07bc29a853f0816144a2cac3150352160417c829d01f201f40378049142a08ec50f80930f8a1fa42e6451380de15fc2be80a707fa25644ae85131b590c560d480f900de012418a8dc70126173434e8645035203e446f4315835203e403e806f0092371c04985cd0d3a191418a8a7f0aef18343e28aa8862b01bc024809300fa15fc2c085950ba21a1433481a901f201f4296857f0a6a0c542cb846308d216845208987061615da46fc07d00de2b1454387c51575217e51c8a1c8f8b0c6c3e241ef83de2a1a31dc14902962aaa02fc04900bd06a631d830310b618ec01982ff00de06a454e8a6f0b020be41428049047e069604985cb0b9e1a6c34b85b50bf201240d241a98c7600cc17f830300fa03dc2c385850afe06a451f8a6914e20c6c42f823b14c62a6c6d58a5113d204e40e9811b0f2506a631d81a9006506960e380570006069207dc0fb150d21f62c082f9050a0bfc1818049148a071c0d2887f02be28f242fc63b060628fc019807d00de01240498d850b9a046c34e89e90c8a36ac3e28a62835318ec2c082f9050a0bfc0378049047e12ac0d481cb038e2a8a0d4c1a90125216e0a5813f149920f611b887e8c7720f4555814b107a29ac037804915522a9c11e860d063612ac04985cf0d2e18ec1af83731559178e08d85e2907b08f43f1807d0afe14f429a84bb107a29d453c859714ee25fa41ec14900de012404985cf0d2e17e403e857f0afa160441e84ab11b225fc15f82ef0b2e2a1c43e81aa907b05240378049012601f42bf8581158a0c542cac2bf0b2a23723f4c69d0c8911962cb84648fc701f42bf8581156a29bc55c859711ba0afc5418a9b14b606f441045fd94c636ac4f445f794f212a456345f593e236ac53f45d38126361c07445a581ee160409f85a5148e0a7417c45bd846a08fc5324519951636ac4fc41858b9a1a742d485cb0d3617d42da806f009215f42c081f903fa07fc00a801902ba059c5288027039e00440c2805b014a09a41b8836d140229cc42d8a6c870f012425581bd1ad90c562e786970bf22a2c07c8a7905d608f4024857d0b0235fc0de815f03fa069400c8285051a03bc51142f3851a16f20f7cac5047601bc02485810126173c34b85df03de29d417c8285053a28e451041ef847601bc024816303de12ac6b681c3152901f61798ac50a7a14d42be8581157601f404d809d012a293454a89f506062aac6d58a8709ce0afc55a84b11586129446f40ff94ea2b1429e85350afa160455a84bb0956237a03ec2f3158a2aec03780f70092) (ReplayFast.packedGroup 6 0x15f431d80e7139a2aa453f8a47155610e43068dc709ce1abc55387c50c8a1a742e68093012e35c44f840e781ce2aec55f859700fa03e45428a4b005a274c2c385850b0635c46bb89f3027208ac52e811b040a1e82073c07d01ce06a629e8535096203840d8415380720192083c02d138e118418a89d6820b161c2c1857d0b0236340fc40ff857e01bc30288e303d6080c4fc40e7805a161c2c289db08c2275c4e08315138e36ac09c85e3137101f6073802d139a01f407dc5810afa03840fe40e78b0201f42be81fd01c214d429e84bb005a15fc4e289db13a211844ae89d681c30054030407d9b8a01f40708aa915762afc15f85971ad503860708aab158a0afc27380fe81c314d429e84bb087216540708239035103862bf8581057e0c542fb88d881232964077407d94562a2c29e853515060a5c54384bb1b6501ae01d806a805b144c2bf857d0b02024408a801903fa15fc2c08091022a004c00c8ac101c203ec03e86290066169c0738d9d1b2a0734351819504d200b4273820313e500b62bf8581022a02846c88117156e0384016808d140615dc01285d881cf00b403e8629035a139c4f3409181c200b4046809101f601f4024857d0b0228a451681c3057a1f740fe81ff05f205746cc40e1805a03ec03e85410a6a160418182f905fe0a945608a25028a28da016c0fb00fa18a42bf858101c203e417c8285053a00b447081051b2204542d2811701420c0c1c384e7006500b607d80e10b020be414e80f901ce00b42bf8581057a04540508d91022e03ec17c828506060e1c11d803281cf03842c080490afe07bc08a80a102a6039c049807100e6041a073c0fb0b020be414280490b96173c34d86970b6a177c07380fb0b020be414e829500fa012402889fb142e20046cd41538afe160408a80a10032364408b80fb05f20a7414280f900920c0c1c380711b0a024c0a98a0e83df038407c82bc81c303ec2a0853501c2041456085a5034b363c17f82a4820b027404d80fb00fa22a451240e181f615fc2a085350afa160407082f9050a04145608d91022a35d415281170032028417f81fd03de0e1a082c07d145208fc51d40e181c215fc2c08115014200646c88117158203ec024857d05f235d40fe8285070e01c404985cb0b9e1a6c34b85ed0bbe055c0738a0e81c3038403e8a2d1452070c03e8a3500e603ec02485810126370c2e78a2b0d2e17e46b282f881c303ec03e80490a8214d42c082f905fe0a1415280e11582286451a8a2900e6069207dc0fb155201f407d8629020a29ac07c8a7f0473139c306410580fa03ec5068105029e2aaa082c10501f62a3c03e8a310afe160408a80ab140e169450985b50d36172c11880730092024a07dc07d0c5203ec07c82bd15820fec07d80f9057a15fc2c081150142006408285a5158208e4024823d143e2a14038809302a701242e786970bbe054a11ec0fb01f20af42bf8581022a02ac0508019020a1694560807d0c52169c11c804900e6024c03e862901f201242e786970bbe08f42738dbf1b7108f62e5869b0b6a0124505802500ae077456340fb80fa03ec08283f9047a11942d28ac105ea0bcc54942f5847a04141fc846509ca1f740ff80730afe160408a80a11b22045c2d28ac10092024c2e585cf0d361a5c2e085b50bbe0bd428c887b00f227a402b82151af9146603985aa85eb012450b82f514c913962bf8581022a0284560851909c9119603e8a3287f3041403e862908ca03e415e8ac10b4a0fec11c82bd0afe160408a80a1158201f431480490b7a01cc04985cf0d2e177c1fc85d109ce373407445d1809236c454343f987f2288a2dec049150a287c55d807107fa174a2d3ca9314f6139c54c446580fa03ec082823d0b4e15fc2c081150142006456085a508c916ae0ff886e88cb15f42c081fd08c9169e29a853d097601f451d8a29095601f451681c3146e165c41c42f394e2287c0e182f28b4b026c04e85ab13d915de2bf8581022a02ac53d8a031426298a148ca571b6a29ea082c07d0c520a44306810509ce2aa2082c291020913960248a23151629e40a6828d09ca178434285fb10fe072c56345198afe160408a80a1158201f4314804900e6139c5318a15051a039c2f086850ba2024c04d8095148236744f542918522144e07c82bd0afe160408a80190c450e1e50a878314810af603e8dc4852301f4314857f0afa16041488ab91466045400c81fd1506139c559429180fa03ec11e86290afe150429a857d0b020e1c5608115054e006405081fd08ca026c04a8291057a139c5258d9d13e50a4629a853d09762a1c14b8290870f01f4314857d0b0228ec5148a350b4e01cc54d8dab03fa289c4f1815d012a0e1a232c07d0c52012423280710126173c34b85df09ca139c53882f5143d13960248a2305ea29e2232c049020e298c50a8073051a024c6c38db887f705345118a1f07f3139c50a42f5851a039a15eca4f1b3a27e214bca8b0956298a148ca8b14c628542cb828d1195092631b85b4820b01f42bf857d0b0228c40828a7e820f01f42bf857d0b0228d454281058f9e045207dc14d02a228845608a3680fb01f407d809d020a216408280fb012a026c046808f00fa01bc024858106060be452589e5050a36ac5208a4900661f1432386970bbe17e443e8a3f053a28e45074105820e)))) (q (q (ReplayFast.packedGroup 6 0x4c06d4693877a0f9a348c4f30b1d1a3e359859d0d610d6629a8d52831311ec0c4849a869f0d3c00b83588d1b354c345c53709351a262e5826c8d0f1514232468588960ef41f44681877a0fb218ec54309361264023831d06a119f616f858e8cf70b7c13f4675868e1192339c44f0cdb042c223466b86823532334c47b003d199e23d8479003d197e1de84428cb70b6c2c742c584a60b1231fc46f09d911061db8440800f013431f88871ae6362c00381a68caf004c0ca45ef889a111a0abc1570bde01e2327c0410109052e32781470295193e3278c11029e3122327c14d02920544609414b8296052461646478b8618e2322c31b06e6190e1af824900b503b602583fd0ffa34ec076444988fa112231dc02906da0d7c12480588c6b00d4042463181620432317c4f5094112161c18068834b12140d2462d88a6163a315c2e704f90c26110835085670c242c7421d843a0aca314c25704f9189e00c80d68c4b0c142c745c58b8a01ea311c4f7093d188652c8d6e8c3711dc24c460d8a36163a305c31706b9182602383508bdf170c2f7460584420d52301c5a50729128623b849e844f089c25045e7804602542f345fd84a60b021cfc45107d104ce099839f010917ee00e83528bf3152c2c740c7879a031a0b4c169032917de228858e8a5335ec25042b38742021a113c5fb0a520aca111c2270b16088a297c33f0a0214bc24c45bd8b7a13ba2faca4300b117ce1ce80868bdb13e411445e780f217240f6412f825e04c42c74221863e0c742a441eb844207aa2f1c61d0c21178617181388bbf220c1af45d9809a35b2002c04f0009174e0388a2e8b5b01cc3e244618086350a016c02d08c1040602185ac80b7012402d40578092015a02ec04900b90166024805880ff01bc080406d80da01fa0f6c07103d9040e037810286c3013c1b0435f809e0d7a03cc06d00f10e36039838c86bb013c1ae4365809e0d921b1c04f06c506ae02681aa834f01340d340ed809603b2074c04b01d103ae02580ea871701cc1c5407b80da01ea1c7c073071d00ce2a580328ba31a6434745cf8d3219ca2e6c69b0c85172e318861a8b8319b433345bd8cda196a2d5c66d0cad16a634486808b4f1a2433e45a58d12193a2cac6890ce912ee35084ba8af31a8433d45778c5e197a2bac66b0d0d14b634286688a531a1431245198d0a17ca008c69d0021144e34e863489e31a5429444ef8d2614a2272c6910a5112ee3458528802316a400844a1809a20f224dc54d09350a062a88280859f160416743e98a9e0fa224fc57d09e111162bf8444888f15fc22344438afe110a24cc54d093112762a684a08907153424e44658a9a127a1f7c54f07dd0fae2a783ea87cf153c1f343ed8a9e0fb2224c57d09dd09fe2a8827e85071544141427d8aa209f21fdc54b0af10b562c082d485a3160416842cd8b020b321fcc57f08910e1e2af8d52864315446054315807634da17ac02d13ad0bce01689d485e300b44e942c3805a274215ec02d139d0ac601689ca854f00b44e44297805a271a148c02d138509ae01689c0847b00b44de4239805a26ea10fc02d137107e601689be83df00b44ec41eb843e163a0d2c483003d061627b858e826b185c088c6890c11041e170822481f714042c740f985c604d2019c42b0065039e1e6870c806715842ba402180fa150429a802115820692010c03301f600cc03e8d7100420c0c158885b0b0e161409c80730afe15f46d289ff0f861ab421c8a75149a2a1c4fa8237012e3612010cdc500fa0c0c0108a4109ce180a010c033004201f407f80330b0e161418181390afe160c2c080e71b4a27fc3db81e901f21e72073c57f14c629f44f5811b0f260724544402180e610e41c48a75150e27d40268237012e28440108060806701f407f8303005a161c2c2857f137e272c4e089c500662a6c6d589c3027226e40dd811b08c21e4a019c0e700fa00cc01689c50afe14f429a857d08c2274425d818481ff0bfc03e40f99aee08aa073c02d020d01f607c807d005a15fc2c080e7022a004c03089d3139a01cc6c88121022e3674560802d139226f46db89b9137608cc025814d005603fc4fb807881ff00b40ff82030fba271a07cc11100fa2b042bf85410a6a16040738115003206bc18582a281cf01f401680ff00fa039c07c41a980360d5a07cc11101f200b44e989c713b6275c2cb84e71b4d044603e857f0b02045400c81110afa16040fe411180fa2b042a08535054e15fc2c08115002603dc0888061005a274c083c9c709ce276a07fc9cd01cf161c2c2857f0b0201846b88013006e0b0a049c0190fb501f603e80f91b8a024c03e802d03522732049c10701ce0afc03e80f901260a440a485870b0616046bb8061044a005401b80350b6207ac14282f10c561a7407f8a93141227cc351811d0f3103fe4718a9914c2058407f41eb8a7a14d425881b2835b0a64077410780fa03e4016810713b5039e049807d01f200b44e38a8514f6161c2c285831aee01841128037006a16c401d8a0313d61a8c54083a7023a0e4c3cd409380fa024c0d4802d13a6238c4ed409380fa03e401689c71ae201f407c89eb005a271c54280930b0e161429685410b060c2c53e8d7714a609f403080370b6200ec5018a81074e047413583930f49024e2c3831100fa03e4190802d0afe) (q (ReplayFast.packedGroup 6 0xfb252cc9a1135e264a409c17d102528ce2ca85fe930714ec33048a5855609b23f5c581130508ce11988a489cb1674439884f10ee0edc128855708de13942e885a90cc628cc274463f8e9a16743a041e583ca18fa3e2c7c507a919a63268394854306043f5425f84be1a6417b856305721e54150434b893a126c1a5866894af09441364a53904209d23e4c5451a8d1f1e3e487c694a305f44114a4f8c2a09b4526c2a90cc1292e0bc89c08fbf06043ef4a498a9625ea4d7c4730a1e13a2119c5a104651eae434859d10c51e9e3d5859d0f4d1f262d087c8931b24942ce892e912726bc2ce898c9123224c2ce8890948f0b5c12f82f7059d29160c189c893d300fc04245e3851e178c40f48ad93d21f362ce85a112a11f1e3e6859d0f8d2296456859d11491a560c0869487970f2c1e74a43865a352a32dc5810cb5100e2018404905b1384264882c9483117c21d495588ba255249fca410b36167449f4a41929e168c4a14a3f947228f651d859b0b32267251dca39133e167c4d04a398b3a168c2d089b6946f167451ac5a30f11265e4cb89b38b3a168c4d94a338b2210ea518c01b002e0372517c017033519de2d58676945b07f40bac17502ce126a4a5cd231aae15e24a2c945129528ae2af84b0928b14344a249478a16143c4a34a2981821b2a1e3c3c70a91289e1db84411aae0f3a4b0c45f12c114ae295858e858b0b146ad8d80944b14244a44a23980230142cb8c029443174433f498b931e166c4c54a1f8a9634f24cbc99b0b36265a50ec0c10d8128664f683d4942f158421748ef8836107420788ee942b106c207872893f7105c39f49e9928216644a147c98b321f22119c599114d0006119800081db053c07649e393d2278a0b7c16f13f501ee015807a942712f434a466d889e19b2508c0b101dd04ce01e8132941f11a40ac4a0d80de01c4162420b8306082a201c4031b11282e21383e68f4b0f9c338c5391aa517fe26187a483c7078c34a86710bfd282600c8013033527ee14981b28c8711dc27a849a86c3096416c82ce83570c5c1b040058c8600120b1c163035527de67f8d0309ce334a4e4c32d0d5d1e764fd879d1879136e26884da9217242c48785091221242e286850b1215137626d890709ba201226dc4df09b620c23d4c38300c91e7e0b381988f2f0ef422344818902007a3cac16d03ed1e3e4e481c313ed17ae17285ea8f1b1e343c7879703021e7a3c7c17d02fe1ea23c6c78d0f2a060c3c74a0782ca06ca03fc4ab00fd280e22883ec9403048c04249ff876e0f3a0abc09702ad27ee08f8119172127e60a783fd01d127de0de8c6e80f7047c04b807a93eb0e4c03d49f39aa614e41f449f189f623824f6c6590b9609d24f5c36f06ea2d2a4f1c9e31a0e0dec68449e386ee278a4f4c36d06e60dc468749e796ae0da45a849e593ca2d4a010c02105e127965a6836b16bd278e1bc8d14938311d424d44b993822c9217dc2fb0b1d12d625c85370969276e4ed8c3b023a2e624edc11f02322e3a1c5c31b071527664eb8ad91592046c56b49d793ae2b3408e8af893af047c08c8aca93ab060c24a4643801e000c32145b78c2a09b2289c4fb09310cc619885130b6d274e236848c93a30b841268312939f158c15c8660939b140c2c749cb87ee305231dc3170c75272663081cf192d271e0dc81bd16692716128818108da1a542ad8d329387270c6648cbd094a332a4e1c9c31a2e129c68c49c3895212ac69049c183722ce234bc2e90d2d26fe0e28b04937b314c58081cb18b526ee5ed8be903ba2b6a4dcc44f0b1d181e5ff8ae103962faa2f5c503031e1a1c13e45bd88ea12da1ffc5590b7a0ffa2e9c015035d001600281a68b930b6c16745c7862e0da41ae407f847e069a03cc45307cd019601a8064801705c40d74001857e080c03c807f0002002c2e440798bd617a430385c70ba6000c03c498385ba34aa2e4c22f0b9106ae11b81aa8d330b5c34c49818e021b0c060874292fb2f8c5f283f7177125ee2c082d70b1d25762b4854892b300dc03348f5885a0cf2290c46f0919147e28f85210f9d0f2e29183cb0925238e2c58589027204dc01e808691c311d424c44038ad2100a46fc25d019a0a0246ec2e90a0a020411448db866a0d1400f41a9802606a246cc041011522a658b8ca306da3292441cc8f194e139c657468988de123c344867890ff0b7c13e487d8b1621ee17c830c885710ac3d0486f8abe198242fcce9185a0a2c658485b849e0c4a42cc5610cc120f627d858e906b2f445e2811b16e520862ca8616903f09441374801979a046c5b547fd970a2e241468b8c8ff711bc24747e788de07a427547e388521f6e2b08d528f9f0f443e2c26f0f87172c32c47b78b2a12323d2c17f0d291a8e18d86a28cfb154433e443d88b610f23d0c56107f51e7608e8b9a8f3705b40d8479986f2075c24588048f270104043417382e605d42a4478382ca06c21b1c4ab06c51c7e0398d828d67083c0b381f48383070459c81c7193907060ed81c103b22c92358c59f0b322452336c3c30cd91abe23784928b93080c2e446ad808603722e4c0790b921f9a063c031018d1a8e00885b68d43011c00f469f8ace152234ec4a506bd1a6e187812d0b1d1a6617b825f05991a5e22a808102791a56236848e8af30ed420783d081bf15e433740db81be) (ReplayFast.packedGroup 6 0x25dc2cc898682d3199451f413782ea29ac3d2825f026e0b440858169072e24fc49e8919117624dc4a188950c060e24128893b135e2044431867f055616da1cbc16905a2042c09b825f02ea29ac3d282ad0c061bfc3af83b70eda1cdc3b987130dde1b64396876b0712155c12882ab064e11cc1cb416985a205d43d2816885a30b740ba8445087a0ab209bc25f02ea29ac3d2813701ee042c0b482ad0e821d7c3b6873707120b4415484090cc2103429b8a270646144a168c3b71a52198c30a86ff0e261bbc34c86d8855b1dbc119c59b0ee505a608580f714d60b742c08259057609fc2048661017a04a4206855f14e2265c49f8469076e0f4432a86510b523554119859b055904de16e8a83088a04dc2c487c909360d140b4413785ba11141328a61026e260a132c0150032229209bc2dd14c2099409b830103ee0b42234c9770b3625ca222c2590576248a21fc251076e1f3a09bc137027200f406e417594d61e942a682dd0b3a1f3403a8175115624fc3d589391236253444c84fb12f610f41c4825f01ee049445e8251102a0aac0be826d0c223554222843f006611a4474860318ae13344a448ab8f9a29ac0ba80750b3a1e94497876711231e1439e89b50e65223e2ce8891115626d4447492f84be167453582dd006628dc21e80f7125e252c33184450f09252e2ce86150e121c74128894b05561b924a5c26d0dee05f4372492f8b3a1d9a496c59d0f111f363d287cd127e22b413188d08f9b24bc2d185a10b3a29ac496898d136e261c13187cc925b24bc12c85a30b3a29ac3d282dd0b020aec468827d04fe00cc6a380bd025229c4496896d130a26cc1c4894a925f29ac1b048e3925e1c9a208c4110e590d8616e82590216351c19083610a9a113c085830111c625ea332c4fb15110f161e28d3084c70b7412c891f14fe13ec13185130936042469a456587120c9c5478a270cca107c47385a90aca29624a0c3810c71248e6a3827c8acb11d42a685650a920f14491441188221d42497c4150e7d248e1a88d310905247e06781930501234615d88c58cc2285c20448a581ba110234cc25114d9180e27d855f13e2292c4e045a584a205f4452456f8882010409d446b91b61262222c9fd123e2a3c49a443d950613ec3e485a509350ab64b9892313220e244d7426f82ca12da119c927151e25da03ac075147e113c16e8581107905d6085844f088901d61198075130e16642d0897680eb29ac137807502e9098e27d8a890f92098c13288da82eb1e9416e88ad0e0a26341db8389055a167451c84fb0d322344128846b06460d1419a817514f634fc07b843d0aab180c332446b89f627c44a0855b13610ab6382898d07121e9445683b705ba26842cd899d09f61a6446282510aae28844a089c1068a0cd40bc817514f634fc07b8829125e0aac2db866280eb16842cc87a514d609bc16e88ad0e0a28ec43c8927076e13ec1c48699118e09442aa82ad12820c8c1a2833500ea0e5c53d8175082615bc2358473059a259c67f849b132a20ec2b284b692831f2424c80f708d63544694469982ea1a62325c475090509be1198a6b151609bc2d089870c961f361db859d0b421c1448b841b064e29d44a083ce8c9716844c6426f951629ac3e687a504de23144b2897513320944523439789761744308864b0cfe09b41cb820509d9291e492838911fe0c9c16e89a10aae166c4ce84fb148e239c51089f113821594525c047063a29e40ca4a219326288452c4a4789f60e241e78a270caa03dc2d48a5913e227042d2c04702d109be2cc8a4712ed01d616e89ff144e195432c80f70b4a172c541839704de09b403a80bd02f204ec2c4849a948f0edc2cc8705118e24045438a3b04a21554156841f13fe13ec32886590976172c239826d149626524dac3b70712106c19383cf072a25062d286548f9b29ac54287a50f9a1c144c3898d148e0e2407b8931144e0c9c398492f924a25944ba8d2913311106043813a887b10f4220892f071226d23e6c7cd12812a165358a4701ee2a2c2cc87050b4225dc5438927150a0e245134a8f876e34a2546c015003a0d42545c7a511592a265418d4709351a7e2a684750d3d10f61db843c950f249c193890094ff11ec23c8a7e950b107c3964421928610844744a838a8a11ec5304863902205f4431496592ea0edc4a049318ee21cc420d874a82eb05d40fb48ef94f60b32473c8e711de105c3a548e791ce2a0c4b248e79262250420c88e69507104c20f88ec95031ccc2cc873092cb23fc2088964913f096406982bb04fd226e44d88a308b2227a44dc45d08b6226a394ca7b059d105e20b84210e5129fe16e8a7b003e04245304a7d8e5a10643a84a7b84c6099400f47358eae0e2439a471193fa1c42510c473144120f62a6883c94f315342c0826308f615223d2c45305ba15342c08a6b0b1e13ec53c87a506820ec23d2ca3b08a60ec421687a494f3153416e858108a6163c27d859b14ef16743b74a75925e0e241ca4a7399fa33c41c98bb094e313ec2fc4a6f8a720f646a94a6d82fa09b23e4c4990f921272535c54d0a021faa532c4ff0cb5255622d89548fbf060c3ef498792ea16744c34a638036005c06b4a6183ee34fa52dc54f09fa11444bd495f88be257a139c6150b9e09cc52d849294bf01141a94a5d94a61aba52dc323017a))) (q (ReplayFast.packedGroup 6 0x26aa471c1c3174d237e16f827b0625118613d8460918f06d40d8829b02e11dee2cc877a814f029c07448c382e607d22fac1410be90dee1bd8371186123066c881f8917f0aec20448bd86360d7a45dc02300b122e6009801b06a522d600e801b11691b26364859f0d8d22d613382208bb305b40d7400f816203c2004c009001e1762459c1d715b9041e27f8106915b02a407948ab8182207a345c98304fa162c34542d985b20a02452c57d09ee17e2451c47d09651a2e34586608c530b7c314489f856a3582314c2b50c51226625584a719f122560b881b291230c6c1ae42fd85fa163a3cbc44b0f2d223e2bc8da090f3207c2bcc7c30af117d604d85f490e7114c6a7487185120a1c611486b994a0ff4655486389fe213e126851c909713cc24f46758a0219d20c4c50303111eae16c87aa8d27112c349469b815203c22efc2e30d3501fe25585df00fd069e0a087048007015c00181a6905701146a480d8902b03046d0481185ca163a1a8c04506a120264f189e490073474689837316b902ee29c853b0175000604c80008fc70c0c03e42a38a8a14dc15147dd877a0f0408a47d9808a0372084c01f02121ca23e7cc8b16be06f466347cd8dca167436c466d832619b2104c1e90411087e0218194839b0a9c0e6821e8f931f246678bad040a31c23e4c7c90402081c5d447c9973a080c63544c989c2132441c42c183d20b0214bc4fb093507363ee81cd04060a5a3d5c25904fd1e2e3d587730b421e2a3d5c5990b3a1dc232bc0190cad1e966608b59038633923c9c04709311e1609c8ab702791c1605180e88d9f093411646af8f26127234cc5990b421dca33fc54d0b1e14f424d4673849a07f4112441b8836166449841ed89ce07b21e3c0f105490f162a686730a9a0f1c1e2466d85ce19b2339c25712b919be2ce88028cdb34c42f980c904fd19a601280588ccb243c265880c882f105c53e41e182fa0782329c17d1b01194615280b50a910f1e2b483c68c9b126c2a2827c8be7096c12e801e8ba301042f945c1878612022dbcd1f1a0a165c68e45b399be2d240e18cb28b232bdc1fe8b568acb159464d81dd164515960e281cb166d155646f828104b6007a277c0d3050510865a28cdd038632b220fc4531a4a007c06583e88837106c20f84208837245c4a8841b1341107e20f841d12010e5e1cb875f08be1d42274ca1511c5076e3b384590eb907060e081df03b6072458a44e5815a02bc2a444cf89f215f42c7446988d2324c0e58b2e8903113c2214469838a077458b444589aa135c2678808887706043ec4413922e166c48943b79a66284a1cac45307d10e260b38d5c84db1b3c136426588fe120203ac0750b3209943b942d189ae20aa150c04706a609ce00e819884cb168403ac0750ee201d412fc59d0f1505a62098750821704a43b44075821601d43b4810b00ea04a62ce877a8217042c3f181290eda042c13282dd04be19cc229812900ea160423782ad095e1d7c37f81690766149c1dc886b12ce24740c1838904e619fc27485910d3105a60b488b5109e231c45f83890306117c34c416988de09440b484ef0b821d4439b8773071229020b4c5570aba259a085c1290eda01d4085860305421994094825f00660d3c3af86ff0e821cdc1c487050306139443c410b82521db412f81290542042c332816905a20e5445a884f111622fc45d8389065a060c22f83b90b661aba1cac25f02520a84085866505a205a42ab846f0dfe09443a083b7097617443378663072a21ac522891c872b0edc22f843b07121cda168c46f10e6254c49b88c31142194c2ae83b508d105a64b3899b12ee229c4a183b908de259c43c88c7124e15740c182511a662722085c2a102520b7412c82bb088a042c204840d0eda1d7c3a081690e6d0a862c082dd08aa0d84156812982521f8c094867308a6167412f82dd0b02099451b84af0e121d9c15087850b3a0b4445c88c111660e242aa42d188de167412882d10e7a0944237859d07120ca42db83950ca21932168c59d11ca159447842a19ac610b429c840907ce0fa41548323017a0a8452e87848543060c15042658ce619941de82d08253167412f82dd0b0204a42b086030cda28dc257803304ca1d9c334859d112119a62ce88bd0f56253448d88e904a2060c1c48329149e19a2132c59d1132223c451412984be0b742c08129146e12bc132859d0f0a1c742ce876708de1c24128873d0eba15961c485b68253152c16e858104b20aec222827f01ee042c05e812902420c4c30685a30b3a15944c24705865a0e240cb8c7a8d9f20843574699832e321a2aac3290aaa348a2dbc55d077216da2d9c5b30cdd19ce16e889e8ccb152c03a844f12f60994283465391422914490426585ba042c339854714c20ef42278581095e0992328c8711182060c1288a4f0a7209ca301c5610bdf0aec33045b79aa2348a150c2a1109515963ae89fd0cc6194c2bc874c895f11541b042b78ac60adc330446984a234ca21ec45b08ba256a1cbc45b08ba1d3a1b0c4fd0bf10b4608585ee84c705fc36741e5834612ba0bac18314ad05a61c4832d13fe289c32a80f70b52079469f4137865a27fc33b849480eb0b742c087a514d605d409b80750e0a09641b0891f02d203dc0848a3d04c60b4445683970b3224942b288fe872f249c2b2890085a3) (q (ReplayFast.packedGroup 6 0x2e0c5c08039094a2de201ccb811ace12145be803916da35dc5b581bf00fd00e601c868f00d22de45c08d6716ee0dac18b835f0c82013c0488b690f362dbc11d81b50286175404f8b710f060eb40d880b30312093a01cc007096a00ec01c8165003e11fc2588567080d00ee25a8d670c9600ec059cb811ace25445b5806916f22ddc1b5831706be18e44408b6f044605841d68b7b049e07fc0d540b1829e05444e4406f88ee1192026c09f16e2026c5b4830306162dd45b981df170603ac5bf4009828a1c7a003cb7f000e2db400c80090162128c0d84009800e01bc5b64007809a2d94004828d000e2dd2004cb79170612ac0584007800e2dc40268b65051626da003cb83013e01345b2814f16f20ff40d684ab1366001c004836481632de40268b6501422dfc0768b7a80df00646df404d809a2dd40ea8b6d016202d41fc806f16ce2dec5bf8439170612d45b68b7909562072037c16d159218845b981c9170101360588b6702920bac0ea8b6d016606b40508019170601345bc8b7f16f612ac2cb843900de1a0c32485150b5a138c0f68b6e80df2dfc5bd84390bd214b40818463022e05540ad8b68809b2e0c0588b67029207545b6804d00de06b46c5888702c60fc45bc89a106c62ddc1b3806b137e2b220b1c0b116ce01bc0d6814903aa2db40268a1b0aea35cc5bf82490b2e0bac0ea8b6d016602c40d680190a2a138c0f68b6f02c60a1407a41ed83fa17240fb41d581622d9c05a80b313be277414a829f053a0a642a48b7516e607b423e8b8303aa22145b782bf110a2dbc009806115922dec4da84e70ffd06b60d68b8283db00640d841ad83da06b400c824104762dd45b781af0362112427c82f703e90a5600c81ae83db06b400c81af035a2e0c11d8b6f110a090417b8b7483ab0984058829d0b921e5416a41ad96da08fc5c141ab847607b20b6c1cb170105360b981fc813f027c04e8b6901222b22075c5970dc90386107824e80bf05345ba80eb16de023c5bc8b8316f6129418d803b1592176414a805f16e500ee0b685d901c200ea0a6c241170503ae11d8b82807706c40308b6500762ddc251809116d22e04142848516fa0dd45bc83f7132e34ec0d540e19ace2e0414c8b7301c206c4030803916d6254432581d50db502464d58b7913b62e042428b7d1ace02446bb806112a2005400981ad16ca0fdc0d8864b080a2062048cb8116f226ac2428b7d06de276c2e98b7516e615c4075809116ca0fdc14487f10fee10ac3f940eb970226ac2428b7d16e615c45bc8d6716ee276c2e98b75050a35dc4a880eb16ca018414f801507f620c432581b081d705341fb80eb0bca19042e349ab970227945b981d5135527965c08d7716d607441858b7093b72db45c08b831aee01845b5803b037e121403f8b7c8ba701845c08015035e0a745b282850362128c01d8b7700722dac2e98b7312a207543258b79062e0dac1af88050c7a0e0c5bf8d3916fa053c07545d3852a174c03041438282050c4e4cb65053a2dd24dfc373170126de17f8b728493129c5c0405f86e6077c1af824900bd26d60ef8b808d430884350422396de2dac5b88223040207443f040638026018a4d9c1c5170126be05080ee935735dc5b549a189560c5c1b2499d84fa3584428c04301b120d64288834933707740e78c8a931b26343a649998dd61ad406086e68d3b0c5c34e4997828203ae1fb80ea9323011c1ab48a38abe228a471c8e318ea32b40de8b4491c7238c0e581bf160d238e62f81d7162d21c60da85d91095074e0e98c6703be2c0a0e9c1d303aa2c92234c2a910e2217a210c42108d22b440e28ace88d3072c0ee8ba088432ebc4718ad4838307042348420931b28a43844977890a12e24a5c1bf03962c42303c60712962ba40e18bf4816f02dc086494b92ee071456e44b9897226344ad894a931b12e40e881d7037e2c524c3c67d05c6036a4bdc7330b3a1cb2474c015003a0d523cec79d11d125de0e581dd17d525d6102820317b5259e2828d2e92cb14ec2a284b0900320045df495d972630d408e8bcc92b7072c0ee81d718b904d632981350411254e08e8b94911b276c446495196d6122c5bb494b937e2c0a4a4cb1309ce2c9a4a1cd6306ad0d2e280834a927b140424c487789fe17e20f9c3210f56010c0f94211842227ba37cc6f90e1a030435b47df8fbe294443b493b8492224249cc24900b91bf61c2864f873a193a12fc25f0ee10e5e37e86bd01821cfa0edc39703b61dca0f9c1f103e6066249bc451114907962ad81e48c0332b4614828d19d5078630081e08c5b153c174862c9263060415582510d1117ee00a85fa925f096c13e49278a06126a492c451068e0f9a25cc92309722c3a491c923038606f4639492398ce073c64e492180922482117c23b046e08bc64f49218096013c579491f8a9e15fc225858e90af16242c68228908f00fc04347d390ae211c0c087d2921f01141f3484b88fa212a428c90f10a2047461c491d8a02127248dc0ab015e111a48cc45307d9245e1dd8a0a921f047c42848ff823e04645c4433180520c641c9833100b7025402d488d911a2de20afc15f16d923a65be8bc902362f52446cbd302362f1a0afcbc102362f3a03fcb7716da2de40af831706d201fa428cb9702322e2a422c845111a05f44284845830205fc42248e589b2) (ReplayFast.packedGroup 6 0x4b4041448d84ae2672238c2e10955033e33680ce864b0c94238848c84bb22b4079825d0cf5201e6888d1706da2d82277c221008a0d5a173c2e709dd054612d80cd02a217ca113ccd91a02089c663480580c20e12400c219010d1ffe12887f08fef094445842dd8b020b72326c955099514ce172864c896f14cc25b415f82be23fc4a98c368207040c22d896085db0c8412c82ec8fe713ec2a68d4e819f0b9c3158283019e17ca137c27d04fe05c4428420584b60812114c26f1a4d089611482248fe303043e247ef8a0a174a3f5c97908b225a2337c66f10190ce619c893c8f7b139406c46e5868e24f2370cd2507cd199623c83bf1a99166637284c98b361b8203fc07f0529120e241849d0a861ef2235c50308d500ee29b85450a7a150c2a6869b007501fe1d6807e845327a411444b182a601ac24e429f9a6211e414f407f80fe1664264866480ff12c403f45e985c20e6441e44b188ea159c2584199803a005c0cc44d78026021a265c5e912dd118e23184d708c6132a1e2c2e1078901fe2cc807e8b4300840e6407f8b4201fa3eac58b0a39106620c86d4819b035406643c7921e0fa217bc5890a390336066801e81d70bdc075426184c20f1a3dec58907cd1ede05580d88f37112422d845f11d91e56040845502711bee2ce88f882e705cc0fd468787721a1a2a7c54f10e5132e265890285bb10142a7845305b90bb637d8d4685bb0b741764411923610423c2c4530d0a0fa41e08731822a04ea394c7ef03061f5235cc1a317e915662ac86b8840b081414046fb821e074c0b880068ab3030437d43b788da15641db471f8a0a287a383c2e3095d1c0e17184551149135e26b84bf100d132e26588048d9f0ee414246a19a22342c21c8c4a8d3b162c4c34691866e0b52326c18f0a06193227ec4fd0ba51a3e12882708cfb32245ae81bd19890bb60b08074841b13f433e41a184aa0684176828e80ef01dc106468789862712340c44b0d011a0e0de8c1a8ceb0ff4610467385d20204282822c811b023402c466b81a60b9c48c865f8a8e09fa04fc4ff013d0a1e1448287184917262e48cb28cb7073c59046518ca2196c4d284d91219196e26684c3120d19464058831098220da07ec45f08b603f43de459f9922071c59542998b3e0a6225bc5450a7615042a3800b096d1926461849e8c8b0954129888a8c5b35640bc89ec8c430cfc49e461b9aa614dc24145f788a60fba2f6c5370a7210b433545918366138623d816509351376400895d023e04645c344db913617dc450444589b6111426e890509c220ba26dc4db1226239441f44db89b61374269880a85b70b6c166407180e201cc66b42c98b222d820f8c2db03e217b205bc2c9016d12462368181092117de453845f113917a64af898e8bab116c22c88f08ba7153c2fb42d785ae0b322e4c28b185d16be36380c10e0d16b64ba80048aeb0db42ba4597882e1cc22bac60b005224e2259c53b0a8a12ca248c4c3092115c649285430ce90ffe20a83b908b20ffa235c18908d50fee44487ad018222ba0a6c53b0a6615042a3814c853b0a741fd438992b6248a000c149000107562be81d4842b08541c441cd9b2a0732296c0951175041e126810680b7008c02d451587e6171a23ec4ff08f913c6225865e89d30e0c4ac44d589ea186a255c4ff0ce5042616e810884c30984328447f8b0e1e1223ec2e10d9d118e26a882c889323ac47b845d11e510ae16b8728883b065c0cd816710ad05ae021816a8823035c06d80450d25029e0a380a685370dac34e426581a2032c132415588da0a6c25e867702a9101627f862c87f701d428287ea878b13fc12681bb83761b3a1b2c55f0b7a101c4e0436385d221da1afc5050cb50d3627f8d3c862f0cb452187b70ca902ce17080b2861b0cfc28942d989d210443a042d588a20f9a152ca53142500ee01d82a485a30aec4c1887e826f060409b429f84ae0f1214ec4f70fd501be27a806e8357013c0d5429b881e290a0ddc197033613fc6d741ad837606b214cc59910810a562b68a3e8527236c289428588da15642784249867e2472111c04514620d52102c01500320362101c27b0d590806362874501821c0a0fec0c1143107b631c835c83ab13e450f41d38156043a058c5890b1a02c434382808377238c0e481d2835b238c0e981c703762c3a0d5c5af0d3905c600c8013033105b60b68ccd191a06f45b1416d92962c9c0eb8c6882d331940e58b0c82c713cc22441618afa1a420aac32d091905461a48a02807300e45d78b9f04022eaa0a1c58b0619049622c896c8207255c22e897081db25cc21e898481d70b5c18740bb81761dc43a5840f0eb502ee05d81690e8102ee20e89fa816b15344e640b3849a0c32058c33b069a0f942aa409f8aa22042048c5370a7219aa041c12501ea02ea03fc2d1131d017e04183a6809b0b8c1884039807233441028c728073081c1018c6c804f0b7c44f400784b20b62002cb81000a2de42528b82800b00e4564800713be277400281cb03ae077c5b68b6b16e6101c0b2829b052601343508b770c762de2002cb83004e00145b6402780722b245bc805f16f62dfc03f840716d60134013407f80722b240398373016201344f0403b82e206c2013c0391592009c3228b7a800b08fc01c8ac900762de41b98004807700e40268ac88073))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc1418541024a02bc1f2860d03f5008609282df004e02dc21981d905e613f401080af008e02cc15040af816e10cc0ec80ae816f1024092802705be154433085350a7609fc1f0858f0a36056c05b41f385be055c13780d5031619940f9412585be008409241d983b2165a0c6cd2505a902ce0c5833b03e500860138021016606340e9c2df10fe096c14180d503e6063c299826f066e0ec20c6c0210319063e1688432831b21fc0a1c25b0c5206bc259411b88321b8a010c02102b62742010c11b031a061c0c7802705be008412c802705be10cc10689cf02860be427881d284df22fc2318216841b10cc10685350cc10086013818f023606340c382df04361e0c010820d04b322fc2318217047f0ec419b81f2842f1a4c0f882158b2e112468e420d85be10cc3308a1f040b14ec1f0827e83e717cc22f411b90c6046c0c3802705be07ca0fdc15b0625046e08d818d030e009c0ad83b1016e114421986e08237061c01382df049a086c08d81f387620cdc4b2845e8237009c4d4811b076107c640481d9882e1d6a0abc65f07d5046e22883a681d7166c499408b963a0da458d403b8076129c2548cfa807732942528cae804f01a401d82df0aa2009c0b082f7004e022c16882df0076190c239408b82b600ec16f8551004e058417b803b05be009c04582b505760bfc20382770aa205842be84b50ad603ac0c9830909a903ae4738431047e118c2db87328117009c126803b09e615f416f8551118a022c35981f30f5603ac20384b50ad611dc16984d4811718bc24f854504dd009e0458431004e239c01d8643088a0b7c102862906aa046a045c2d1004f056c46884130076009c12c88d1011610c447381570afa0b7c2a888090c9e011c0f8827309ea0c4440482fb07320ec20abc2ff01c20b5a045c02704b20b7c3d5804301b202ac69f80e10625009e01d820d03f6009c473808b06160ad4218844516be339c08d81c3080e331a013c03b004e14cc0c58156804f07ec4738217011610c401d857d088a34045af811b03b2071c6738cc70606101c3c182a3004d046e14c86e2811707ec01d8551023609ec13b808b041b062c0c7815783ea18ba045c8e7086211145408c59181a1b2408f8bb7007e08540ab849f0c4613e404541578afa14dc302880882370b7c08d831300761acc317411b841a085c0fd88e705be11145af8c59062630cc0a08d0105be09a44d486b3176e008c08d8171091a101c11381c7198d046e0ff818d02ae046c08f8c4d0f6e3032106c43103f70aec17640b785be0aec189403b80d2056c01d82d10862239c17982df040a18a414581af016e0964190800703f629841ff80ab062212e406c82cb007a1f2436641fb88fa04cc04f40b7851600ec168843111ce0b7c102847106a2127418881fb05e6139c1a780b70419139e01d82d10862239c057449d80760b4414582df08e50d4601d82d10862239c179828b05be13ec24e8297107a151423c828107320d42239c8e708622a0411fc2f30aa2183411f880887ff0bfc0fb82d6866b0cd44e38b0b038631c219acc990cb6318a169c0450f79053636e86d30daa1b7c36c86d10dae11cc12a83fe816f193c1cc87c910560a0405b879d0d6902ce08380b3029a21fa01dc15302b600ea13cc53b04dd00ee01d823185761e2a057c8091501015e1188056807700ec16f8313061e09fc4d480b70a76198421888e70f3a1f1a01dc2df051609ec02188df13a209e406c80af1a8a154421788c50076101c19a856b05a50cd613d827900860364057803b080e12d201dc28b05be2744137842f05b20bcc34f803b0a260eac41542d38812239c179860d06122024337833505a50c261cc8308866b139c2cf888303960cd22cfc4e713ed11a6412859d107108fe1cc834e846f08dc11f8b2c84971bec4844247848e2c8202bc09d0386092c6c98056887b11a442f8c27051a32aa1aac1af0f9d009e15a8026852b044403b427384e60d52145c2950879091e65b836d1975089e1138d008007027411882470c1e16e46dd8002844f30cc663828b044d085e16f825d04ae085a013c2df0aa2009a273c4e71016072440844e783be071c2cf8ccd09ce330a224c79b08921754480481192922c7a406c59d134d202e5ad8b2b09ce2d8a3c4c9e313cd08a62a1853904511e1e6908cdb09ce346a0a8c3e3066e05423adc771082a1d6a2aac2df0aa91dee4ac815305051cbe1a383b08d6325640a9806b0502151c1f5456792161cba13ec27d11f904960ad885a81db049407644e594ee1e2222fc0cd04fd009e013848d0ace139221ec43d05761e1c15d85a30ee110f651f82ed885e1022076c963133e117c0764125887a0494076427d8b3a245210bc27d04fe010c2bd41d38f560c8412c81d3042e0bb22f5ccfb195e12a468142d39222167447d4217842e0b4a291c2bb10dd143e29183d283cb11cc28781e4868b15fc4dc433596822d1c2738b2885cb063c17285eb04fa0cd41a285f282a3054413f469d8302295a067c66b0676033a336c1b3002a019a328c0d10196199a2d7c5af0e9116c61b68b4482a3151c0a8446388c619422c3c5870d39104e358841286970b1c1a5447f8ef6224a19cc58508fd0b1e23c8338829b0b1c0a644ab895616c2096c12d07c2036a255c0131b22161c2c285810afe00d401b87308107) (ReplayFast.packedGroup 6 0x1a640af42cb86de32b2163c0a7188109ae49d852c841f2c5c65281b186e632b20c8c2cb191d042627081ae81a70aec13d8660803f140c2588189020a007c2a689c1123a0c8406982e1021206c4126898d061205b426440d3923a04142f4801f0642036c28189c1096206240d8859901a6061426f84cd0efd06165f48ae9037a2fd2084c58f074608b2082c53d0a06249c24c833f073a01ac03e85a1080e20ec15082b081ab0354135401f88aa0ba4281867f058e0ba400f81050d2e02ac3ca410588aa1534281810505ce2372082c081058e06440c4818508aa140c107854d020a28b417e8108830b11542a682e90309100624985ab0a1d0ffe2ac8726841b083419a41f3812e283a002c00503e50fae00a8626850f180414385c881a7190c06941e1898e09140d181e10b490f861f088f0826b091409a43e18b3a23b209ac17d02690f761f983fd18650f4e1e985c90392077c58c43d3967632840e58cea87831c742ce8712838b0f041e98b57038a2c721e9c1dd038632fa1e0cce31666072c64b43bf96a60fd457943bb99760fd460f43b98b660ee40ee81cb19290ee659881c5163108961708224876f013c0398d8a875321944098896874f011c020872283a7114c34283950bee0f040e9426584ca24620bfc17f0e510cde5a08b4308722bea0b1c1630c9a25a20b1c64d02c5083619b83a7075206e410683f715d90ea658483f715d50e9e3c781cf0386272a19bc33707ee305c3418aee86ab1d742cd875886a30ff45ae434b8bb212e2013c0270d6d0d2633883ea867714043464337841a31ba190c34712390c3e227844684c314e413043098b5e2634286820085ef10041d484ef1009017e02f83b081f7153407d401f8312007c0c8834a85db15fc226871e85cf1f8c15940fb88aa03ea10ac21510650b4e4c5859d0b4626b215ac843098626c2150c2a10f150a8e0348b0e82ff06040bf88488543158c526429984ae18aa103c3a7076104f62cd876e8197032c09e4005800a16b41038bf684c7098c36681810dcd0a4e2ce898c8517055c3b542618a86151c130425984b2107c1a480d107dd0a0e1cf835307d5057e0af89b084c7060c131428185f20c3a13dc5350a5509de00e8a2e84e7094c3fb426f865a0f4a0c6c347031909a6155869c84b716342c34259877e1a4211fc5ed1ac5073603e87e3039a367401641ab86d606aa11ec44b08221a12118c3bb080508a641089d4844f150c3288918842f2fa45ff81cf15d108562ce882282d305a40eb81bf164508363c78b1d03722cca102c03f100107ee0d98a07125d07d636c82af0e25062e0c581f483f313d42c841f58cce0a4a0e9c1d30e6107ce2d68bd883a701040e941f18736141a0ecc52113a61df20e9c0870e6102ee20480ba82ab1c3c386871b0e2e1c2c38a81550e25037e23684ad01be123a0a6c14d128e25120a6c94f144a2532081c1030299071e51a8772834b307c1b88aec830b15f40c2418f8d8216743654187882a1c4a0b8c3b9076d058e413897882a30544076415f8b3a264a0abc59d0f0105460a88103097a25543f54103820625fc22c896a82a3053425e84ca829b040c4ca41438dde167437b40078462001c09fc8590f15049641a89d9038e057a08dc72b0e66116c39640d5827e05040fc8ac10479034e2b3816c819f0f8c41540cd86e22232059c60d076102c605989d8815f10e45ad409f9012278c4f58788804f068c362402189721662003c00700420aec013842f03e619aa013c8bf004328fc003802108660aec01380cf1189009e0138007004210cc217806f05760b7c06982e702a209fc150854106c501be2298455069d009e010800708660aec335842e804322fc3c5400785be009c01082bb000e10cc358400780420aec21980270042001c15d827b0d0a07640ed88031501001e0138021056a01bc06682bb05be154421981d905e613f40928007107a027c46c81af05e6183425a846301a9001e16f80270042033403782bb03b210cc1798125015e0ad42a8858908960f940588281000e2a042a2853b03b210cc179864f08fa12dc32481b508c61f3c0a6406f804201bc13d80cd05760ad4013843307d6150c289822904dd01be01082bb03b2008415d843300420b7c01380cd00de0aec34988090866112410a8d0d19121e645ae406f823601ba092c2df09fa005400e85fb0aaa0f9441e411b89f611ec232406f89f611942a2847900dd03565db8ce719162d7c103899b0d99033601082bb147d02de0e581af198902ce26e81bd02bd02be2a383bf00df0334140402185be1dec010802705be15440598283015e05841f083e500de058c13740af804e0b7c059828310fe096c29d85470c52097419080210afa09a41688643088a2a0405b83e301aa02bc0d6811b03ea089a06ac87f0286074a05bc0b305a22a040f8818f016700842be802705be154405984f302c202dc1ee83e50f5609fc29d854510c6192205bc0b3004e008416f855102c213540928433016e055c42580d510c61e7a092c2df0cc2081420440b38042009c16f8125008e061c0598047054205c43cf84f7034a127a0c3c027024a011c16f8187047d07ce16f8661081214ec1f1827e824b009c01084d5024a11142198216824b008401382df126e0ec205bc43303e502be2a8800a8043009c16f85510042)) (q (ReplayFast.packedGroup 6 0x4741c9824102922812054c2530306360430b86110b5236a43f385930581029e2698181092a208413840a590e2228a051c6170b2a07640854023804600a45da40a185c2133a04ec4d30929026e047809b0ea21d7c390876b0c8a05c43b7409b8b4609d43ac87650efe09cc2e586ce812b0b8c03a81d2811f00ec384408d87f609d203fc3ff04020d6c1cb407b8f26126a03bc2950ca901ce164837b06e20fd468b406d877606f41df400d801a0022032c8450fda1f440c187f48023098c0084063897612241e7405d80ba0a840fa877080bb017402782ab0db1017637f805b85520a843b986d910de1984204800705be0b4430181fb0ed614ec29b840d085a35dc3a8827f0e82070405e83b504860f4432a8595022204f40218179000e1b6443186ef0bfe1da4310818b0e6e032403b86c080b31b941a38226809f0a841e040498b3a1c72020c1b5038100f633084090a6e158418686e5085d00ee2ce86fe806f011c1a9842d132100d65f38bf3037a2b9a017c8cf11961424466402b836a319a012c4d912610046378870102fa1b6a007c52900b5003644c85ea801300bc5f68ca5001a003c01581170012359c6518485195217dc1e685c70e7e18e465687a107021d2c063807f135d00266528b17036200bc5f680250056045c0078ca7194a0c6c027800918a201cc5338a6904d622440f68ba30c820e0409185bf1882017433480a5013a00440628c9302f604bc62f803f043900ae004815b18a1003e0048c5102b60fc40068a6714d203d40078261061e0ba2006cca5183a00d400683f70091003601a800d005e2fb460e80a3194e329418d804f00123144039803b112200dc2ee87e90b860e2c1c6843709c632ac21c8c41007a045c0918ba3005601b400881ff02ba079c0fb8c8e807b0d9c031810e806f329460e802f17da028c01b403b805e2fb4051863d1a7200de4fc8caa806b30746528ca7005e2fb458b8025006e083c01a8890806f21ac60e400d805e2fb460e80a3194e32941c8803719460e4c5d1800d1152036465540358c7a190469c85bf011a1c12006c02f17da028c0048c51006a18d45008c09022e3104654814706d20fdc063800d0bad00de60e8ca5006e2e8c655814f00762c5c18a8ca907ee00bc5f68ca70e0a179432082cb112100ee653886b036209aa01bcc1d072232940048c51005e2fb45338a690c9e174409181311882051c01b8c931ace2c5c012809d007632a41be83b106c61e2a01dc37107ee016400685b4806f193c020821d025d00266558145194e00bc5f68009194600c401b803b007a0d9c1c18b17194a026c02c85b9076d00f60048ca3194e00bc5f6806517460e4c03d85c3007a3292032c03b0012329403287a91151019601b802f17da002465180311956051465380dd076e221c2dc80591122019458b403d806e329c655814500e6013c06e8da2807732a401d865d005e2fb4655800919460f34233808f007a108a047c3f3194900ee0048ca3195618dc28a8ca4806f00dc01d8b17194a019665583f300931214654403b8012328c652808f007618ea01bc08f005e2fb40048ca30062329c01b8b17194a22a40544037809230740178bed00ca02840528c41006e21d431885c101e101960328c8f047632ba032c065192600246518cab194e00bc5f68caf194a029c04a8ca90f522e8c1c98cad00f6191c14d40a7805e2fb408b811f04222e8a032c235195d01260048ca3005e2fb465581a700922c5c0538ba300ca00bc5f680a306ce036465240499a7216ec047800905ce328a004c0091ace083a01bccaf048208ec0c88ca08013046c01b8ca7195605140178bed0092009404d80590b6a16ec31b85cd001214640ac8caf194a0c6c44888bd08b214441c7411b805e2fb408b811f0c9e2e8a06ec09701362e8c0328b1681b327e41fe85e50c82182a05dc183087502a649d8058807700ec65640a7828200bc5f6811f034e365c2f881f31955025628a8941018d00f61ba8cac806f359c58b402f81ba328c11883670236329c01780a91b4a2c5c656803701b200f402180bb174500de06e8ca31b4a2c5c0148ca704620d9c08b8037174614b404a83930b8900de6528cad1b4a2c5c06e8ca30256314404d803b0c7500be60e8ca701ba328c1188367195a029c654802f007a00dc0218ba3162e02ee62f81ad09160cc2053c0dd194608c41b384e9162e3294435826b112215d45d1863d038206b469c816b135100be01783f1081a046c05d402f983a329c06e8ca304620d9c65288910c7218f42e18d39014e310411081170242049c6288ba3005e025c4fa422184620d9c65288910c7a34e40538c4102361eda06ec23106ce0df41bf8ca9162e329406e8c1d07ee329c1358891174618f43278d3902d7049c16340dd846229a4533811b015201142bd8d890d3603742b4825705320a7c11082f702d503a634c8828801b18dc2ed835d001a03a2118c11b118a08c2173c7e5195908c6118811b086908c6654811b08361e84654811b05b104ce25f877082370b9c6518133195613c411884e91152046a118ccab194a32a41b483f304620f82099c2e7194e04cc17e869305d10c6639a874e82670d9c651831907920fc448b8133174600bc1c9832f0c6618dc4488ca485fb109c27882e983b632aa173c3e3195a102425a803b02bf) (q (ReplayFast.packedGroup 6 0x73c0dc8ae50cda2fc2031cbe518e2266412285ae80a7000401280290056012c00983f105b201a43e68d5f1aa614dc2af81b50f9e25ec26c84cd049e0a5c3ba404b80260fc420482d90576152c0cb81530a020bcc02580630c49012e00983f108120aec1c38d5f140e054c03f87cc8057012c0158053010101fe0e2807f0c0d02066bb80638732015604f897a80a7012c0158d7707320e12015c2ed0a0a0b8401480250002004c20482bb1abe00ac6b8822b0bb2354c2af83f101ea076c4e18201177900ae28282ed00520094000868d005500d63e6801307e2076c33e402b8f9a102415d8d5f005600d46a9402b930206046a986f90abe08040d184c3005500d62af87cd00260fc46af8053030206d40b1803480a7004c1f881db17cd012e28282e1006309ec6a94029804a000420482bb0a960b8c22a829d009600a434b82ed01020c2c3988a090ce500a6000804b1abe102400983f101ea152c14e8703004a1f3415d82a90052004407882531b02184430c8da90b56283402983b500621bbc37486f10dea103c2ae80630d1100c6078810b1b0218446d48a0d0b96094c1428055006202a43544055870e1df2029c7430dd61d1c35280308053065c02a897c804b000420482bb01b6012c2a5802500a6369415480130f9a02f414e805505221c1c01482ad081e24fa029c54b12ce0204339830b067100a620482bb0002036c22a8da500a60d9c025854b053a02f43e6801305520d64014871f00a900a62a584090576009406d845504b60d642fc871f0e0e1c0c0f8802880ab05f40c087df0fa6223c43240538002102415d80db0096152c012845500260fc416c822312b20bcc38f8011161631f401483791915012e00983f1017214bc16c402581b61ab432b8a09020a259a000c4090576000402583eb004a06340218570804b1024000804b08c2036422887cd00260aec6af854b12f6014c0c080110e2a0b8405080250181014e20482bb07d619c4204845103060a4400983f11abe22b43e6854b05aa0e6c312820d070e06ca025c45113e500062a582e3053a00041ca85f70f0a0e94298400180260b8c045870301b21f3404e800112f6009620a8769004a1db2000c09d04a202f46af84090a960a74062815d08a2004c1f882e301ea022c38180d903061f3415d82a905e603043838197000200442ae8c191616051c02580e501c6185c30880f10b2a18740d080530ef21bc409a877680a736a4506805300aa13641928a548003102415d8197017a1f34154827d049605fc00080a6813b02f4171808b0e06102422880d903061f3400982bb0552357c07d82f301821c1c0cb884504ea185c2ca811b04fa092c000809c82371c5438c84d90ff503ee0c3897a81b319c419e402998fa0006204801307e2357c4568c19022e1f3458580290bea313c180830b0256048463b833518e22e7461f85d9000231aa066c71b0e2a0a9438b40c78ed61dbc06386ee81831fbc29f82f311ea256203cc67100f102e617180fb0a5e05c2045c0fb0a7e2492022c22902e9004e00987db1036167440b4013870e004a00dc4c303c5004e009806e802f03646a9401380661f6c6af840905521c3c3aa855b0576023c0d180130236006c1f0801700d2022a00dc2eb0e1e06dc0b7875d05ae064200bc40905520aec04780171abe1c3c009881f0c2e169c2ca87550ab6068c08d83e1099a0c8c2488753003607e43ae81e50ead006e204806b1abe1c3c1f082bb198e006c56e837117dd006e1758a63008a035c3ae80ab05de10ac07840138eaa357c204870f0346005c35e82bb011e0f8405e80c10e7e01a400d818b0c9e06d45d2811d0026310a00dc409002e0f8435e82bb011e030403487551abe1c3c0d1856d019a006c18080f502961d740c980b90349064e6af81b483230bbc078401b87c21af40348d5f019a006c327818b836a022a066c4090d7a02f415d808f0182004c39f40b98e0a17942bb859d0849006e05e80cd13ad004e34284090576043c05c80190026006c1cf83e905060ec42c48863032a1a320c1c06b12b20fba00bc387002e1f6c3aa417b892e065a0b5c181065a09c430b86190b2a1002098c5a3131103be0c08130802f005c077816b0a96354c29a8967076105ae3ed8d5f02d6005c3ac870f018e1bb207cc1b5097102460cb86570122080a077c033002e0d5204ac27713220e1200bc017006601be3ae859d0ea1005e3ed801680cf28446c480ef09ae03e200bc4a300de102400b80671abe00740d9817b03060f8417182bb0a9602543f982770c1a12e204ac409002e019c15d8453013e0d3c18f88631ad20a5a037c06902f60f840c1809508a61624037868d0c12027a037c17b07c2060c04a806f013d0256171854b02c21fcc0348363013e0d3c52f8094830715f42bf806906320bc20bdc3590e0d05c603482f282d7102415d808e82b3068c1558008829f0e6c1d8408b848e022c1bb8371196905261d883990e3d051e155868e828b0bbc42a413d81821af2098c17d10d904be6d08720824f12e43e64123939e1c2a08dc2510bc50446193897a81e31c942ce872081bb0b7c15d866110c609e206cc5370c41031e15581e0818b114c12c40998326062a001c1c3000500c60c1846f04a607a46c082c504da185c3088031022216a46d4820b041213ac27685fd0132) (ReplayFast.packedGroup 6 0xa84154825f011e00f4437868b0bde001c16f82e500b602646bb853b04fe010405e80c90486063c00080070bde14dc2898323085a10340bc81430b3a1d3439e807707a900d6047802b80560aac150804880570aac150871280271fbc1d8400f8bea3152001c8630cc221bc29b8003001e35dc49380130b31003e43185990056218c43789cf0cc21584001800f05c20c4c07a81b5001214d400081ad0396038410d821915fe2b4c57882370282025c5a3806306fa2cfc0d58b3c801f273c4378863006206d401a86610a6a000c0188053043621bc43180e106060b844e781b50012011c2b080f500c60d9c01b84a7168e30ac66a8ced1766072c146800e806f0b84431886f0cc214d401880530436018c01b878080c723142e983b0806f1984001803100a6086c29a854b0566273c2b080f50a6e21bc4318303036a011c29d803708d6020c0ad40378a9600dc33d85df02b500de000842d0a960b8413b812d144608041a2896702a200dc21e8a730245014e43789cf036a218c025c1ad0b31011e6b889cf10de06d402381ad04320702023c8630b31000e018886f139e06d40068002806b07042cc4031890a0002001c00310de273c0da86610a6e218c3e687810efe06b4070821b093e1df42858d0280072d1443789cf036a00240ff800319b900be2bc827480571a9c2ce86aa8053023c6d080f0804b04bc37f401b89fe09341124001870e10240128d7100a200bc3e682bb0552357c0008da51ace35dc014847d0022042c14584c30036322c6408be90346039a000c025000200a66b3802880031f3400080138026130c263877880271dd4269877e8003102415d808f005e00043e680131abe00c401587750e8a1ce40c0832d081e322c6878277132100ae015812880631bfc3b5876900570fc434a86790b9609a40aa4025806200bc00087cd00260fc420482bb1abe354c29c802b036a0ec404a8047004a0e140d487d9055a01cc3e7867d0096054424083088057357c0da840900260fc40008031006a00ac127805306ce354c01787cd0576357c25c80910cae023c303838501e6236c24b815d02ce211c49081c50942018c039842100f2030c05f87a500e21a8c2964053805600c43e684090576357c029402b9aa614dc018802f0f9a004c6af89270312281c023806d00e61c4c3b787730ed6068c286802a80e7103c3a2874d08ba270a036c06d00f201cc1ee8d1c80f30d4457a4073839619d405b406d9a2a32ec0e58b5280c71d243a2874d029a131c22e8d2080ab11743a6404780260fc46af80f4806b00c400083b0806300bc0008409057600c427d8d530d1a14dc03d8513075a2a344318194806300040178031075a0d3a018c38500a900be01a80791ace357c3e68001006a00bc6a985370abe00c429a845305c6152c02385fb036602cc25c40479abe1f340178d530abe0ccc07c803508a629bc1e382e31aa609ec29b853b0a6a00bc6af854b00da1834127841f042605da018c23f052e0ec2017c03508a60b8c017867107ce125c018402f806a01e420482bb008e0e1c0cd816502ce057401a84530a96065c05081ff02f2357c00983f105c603d408b87cd0552354c53785350aa609ec1ca840503d6086c6b38421017a0c8c1f884f100c600bc3c38cdb16c208bc2f3402f87e203b408183dd09b6058c05380df04a21434017406382a2159201ac0351aee00d40318409057608f46a98a6f0a6a02041f480731abe102400987cd1aa6157c15d8a0707e22824079808f00fe076c023819b02ce09dc0008353032e14ec37e8bbd083a0c2c17f89bd05b6270c08c811f02261ff438b407380c6102401a8d531abe157c15d823d0f9a004c1f8823f010a195c07981db12f6200c20a8073099a1daa042cd530a6a218c0a4408185760fac23083e50202125c50f4063806a10246a983490a7214dc6a68460806b102415d823d0f9a004c1f8803503b60d246d280810906018a040cc8918fe2c341bb838512f5018e0478181021500d620482bb047a1f3400983f10552357c1918d6700c60c1417f806d070e00d411f8343010202f41f280d7015a02ac167854b011e076c07881691b42028c0ea81610022026c16940819ace357c204800100c601b418587cd006a0d0c0428013057608f41c3823f011e01fc05880f707e2076c191808b0cc6027404086170b2a34b43b084910ec502760098d5f0e221c4a045c08f0c2a173c040871509221c5a040c08f0b4a09a4378824d05a501fe36186bf0d8a1a1c35b4035870e357c204806d1ace0aec11e87cd00260fc46af803503b625ec07d84150ed60d6c0d18cbc80c7018c6af806d870e06d2031cd67024d014e03f86fe809725f403683fd07e62eea015c4c7199900a66bb861a804b06d40b64017837e22ca000c4090576023c20482bb0056012c0008017032d00060258387005600a401280010676014c1d78d5f081206d417f82bb00261f3400883f1055203d40318be518ee318c60c828d0df101fe063871280a7012c19d8387005600a40128001075e357c20482bb00261f3400882a900a6018e03186f90199018e0638a57081e185c3a186eb14661d12029c7cd08120aec031817d13322ff40e88c0c809700ac014802500021f3400983f108120aec6af82d90096014c1c3807f17ca08041ff835b190501fe0be899917fa)))) (q (q (ReplayFast.packedGroup 6 0x4e3c58001085a00844e7802d0cc2004c17083050b1a162c3ea803900be081c01f89770b31004e3c589cf0002004c1eb8021005a002c3c58001085a11441d880e9000e12d443180c700b2004407282a280271e2c010802d0bf2004c3c58001139e10b4010802d000e00e425a804901d20ec403b8059032e00440728b0e80931e2c000842d000e140452d8083049e0242009c78b000210b401089cf005a17e40ad82f90622146c009824e80731e2c0da8039001500b60648d91005900863c58001085a01a40338049004207bc15e80df05850126024805280431e2c2a78021139e114c1718001085a01741d8807105f2013202ec02108a60b8c1d0809b0bc2032c06a40218f1601744e78301000215cc0338021096e021403e809e810b1e2c01cc543145500863c5809900ba0c2c033845305c60004216802107da14fc2a78039076201241d087dd027500e63c5845300ce0fb429f8001085a0b8c03489cf000e00d416e809d00b212bc0cb87dd088202a400a81af07121f32010c78b013201741858001085a114c17180690ae6273c033800701a20f6c0958121004200d404082dd013a025402c81ef007201e603c84b880b3029c3c540398f1600d40f784af010a00e43f087d7017a1a82010c78b025600041ed805d061610b4229806900ce001c1d8820700b2160c282819700fe008204cc06701320282048c197004101763c5845305c6198413d80f5139e03cc3c5800108a6019c330853907da13a417189cf085a0ec40248281013604840488a3700b90246071809081eb1e2c000842d006e01a415840678f16114c17180670bf200042168069009e07ba033c78b139e03d4033878b000210b40a7878b0b06114c171800107c610b443b836105ba15bc45c80d5013503d63c58001085a053c1cd80350f16000421685fb117203d42b989cf0b060f6422982e3000e020416e807b016d03d63c58001085a114c17189cf0b06053c079c07105ba21f2006c78b056e00dc3c585230516128c0da800c81db21bc3c540a38f16028c1a740e5990a039464040e3866e039407140e98f1608fc051c0350761026609080988137028c04d402587a21f0c012406d85c601b2071ccf7188e10e467a406d808601b2067c31105c22664122819119bd02be00387cd130203840f740ab800e16bc3e680d903dd02a65b080af15f9019e2af85bd08ea12dc084858314de019a027c78b139e1e2c054804f0abe28ac25a853d001502a6537878a8137033c04d404f809e057c07480a90156038c1a0847e81d3013c0af859d01d20d04099847e81d31674027815f01c603a2027c0ed009e029e07980f5014e11a207ac035042903ce07180e1006a20344c4404f809e035c07680e70b3203844d140d786821cba027c51701da013c06b83b1068e04c2076c37d0001039e071859881cb0db44bd40e3899a25ea070c4d912f5037e1b5897a81bb0de44bd40d989be25ea06bc4d112f5035621b811481a710dc0894043889e010a067c44b008503361e18042819315fc02140c7806a065a062c015074d02e601a80b881830b7c06940bf801e194a05ec32912f502ee2e588148173007400a89430bf502de133848700cd02ce0cb8185002202c656d81cb17ad02b627f81ba81571a6415a40a98d32210a053c4c112f5028e1de8042811b295c6c0808c81431a04021409f84ca019a04ec0930809026e221804281331e5c0214095878a065a049c09b0b060b8c049822d1ae20b8c04982a70132025406a819d06210256180807c8127160c04d82e30afa160404e8723012600541858061012902766b88096812716142c1857d0b021c8c0498138813735dc04bc0970129026615882a10b020b8c43d409780fa0c0417f80d5033a0a9a04ac037056102466788cef08723112045c60703ba074441d8ada807b00f41a64087807a0bea042c03d02e5020e01e835e810300f40b0407f807a231a03dc03d116901e601e889480ef00f45324073807a1892005c03d001501c601e860c80db00f42c74067807a1522031c0bb075100ae015897a80b71134021405385ba0ec2027c4c512f5012601e829c808f0cac4bd40438ece16743af40418e82287437f403d8d32152c12f4037801e1f3201ac3ad12f61f34007800709f612c44e78001008e010401a866110de231401e82b1036a06b429b854f006e002432b8499019e13c4013810f02b6049201ac3ab008e153427d89cf09621f3400780430c4a0c14020830b000215cc1b281b5006a10a418e840b14220fe40338456806b10bc48f83df03b600d4403404381fe0ac201ac0350085011e27d851c808732f40e58b548083140c4274037840a1aba01ac37306d62d3a015ccf30b6233e2011c32d0302003c0b585250a4e124c33b826e801f003c1568a37001f013c15082a9005600d416f804110de07ec02d82d11aee055c0d1800f164a130c094400f808e013c0208035000e000421682a910de016c2f7853b0cf600dc0ab81a305420b7c0fd82d11aee0704181802b0086218c0cc853501ba1c1c1ab8087022e0d9c0ef8023001d011e0278041006a180c154886f00b6055c0d182d11aee0a8412e82df03f62bb40ef8c24806f00d402082d1055221bc6bb82a10c06097416f81fb009e0a1c1e981c903be00da020c04f055e097a01bc28915d900ae02782af0056) (q (ReplayFast.packedGroup 6 0x22dc49580e70d71009e3c580170056000c154804d00021034013802f04a21fc40888047125100be3c5800d000e008c01580030b5e1f3415c805d0099009e3c5804d001a001c011802b000616bc008800100260ae4154840d0e3e016c21f871a802f008c01586c680231e2c011802b002200d400b80610d8e1e2c3e6802b00060ae4154804d000210343f881fd04a205f442940178f1600ac0088035000e1d243c58001081a003400380230056000c00880350b5e0134154801704ea18642d58d5902221e2c01580350e76008c2808026802f1e2c1918011006a1f34015804d000e05e40be891d10ce044442e4011801a00443c58017001a065c003802301b61f34000802f007203742428ada805f00340cb80070046036c0178be8802f1e2c0068003032e001c01180db05720004154804d007a010c18a88e9002e2fa437c8981008a266200bc78b00060034003802301b61f3415c8039035e005a021c00d000e008c06d87cd17c200e4640403d8f16008c00182b905520134000840d001a019401b87ff0f19008e3c5802300261c1c015892d0f16008c00987070559008e003863f0f16012c01a804f0002004c20680530c2e18642ca85ab004600f402189ff065a042a011c78b0f9a0134000840d001a00440858023065a0f2a029c78b009600d402787cd0006004c15c82a9009a00340338011021636040788075014a13cc036805309861bcc2d2871680cf218c02540638f16000c15c840680a31e2c126800300621f3415c834b020d012e01584e4804f016c0134037809a00340038062804f1e2c0008027000500ae2d18232804f1214015401f801a092400f40098f16000c15c836480071e2c4e780ed0096001c006800304021f3402686f900120562001c0030f99002607681b480071e2c0018055076a00dc076804b009a000420683d10cb2172c4e781b50012009c45583c080071e2c01b80030f160144003813f126a203c033800d006e012c06d804d10c205f45ee8197006a03aa033c00d000e012c01740518f16012c0268051006604f43c5805100660d543c5805100661f3400680370096001c06d804d006a000c0cb80ef17b900be1498040801f1e2c2cc800f009a21e40178181139e2322030c007127d017e3c5804d0002103400680070f721f2c3dd87bf04a600cc02385af0f89017645b80231191016646988d500461fe2025c0590b36012c53b80598096071a029c78b009a0004206813680a31e2c00388c480971e2c00388c50f1621bc019804b009e01bc029805500a20a2a02ac0070c7d014e3c58035021501463c58001081a11b418b84c30f99013e39e859d0e6d012e025878a809b0034047404b80261c1a024c78b0066001c051839b073200aa006c78b05760032014c84d028a21a200ec051042e022c0eb8bda8033162c2c6802a802b1e2c15c8001022e001c06d803f0bb2004c2b9840d05520bfc18281af0016005400c801d076623bc025804d03ae301c5fc80f100520afc30c8bcb0b56034c1e880cd0092303a026c78b0766045c00380db000210345ef8bd901e200a415f8619177e16ac06983d1019a01245f3404b8f160ecc08b800701b600042068ae315be03c401482bf0c322b5c2d580d307a20334573804980aa1cfa01fc185002f005c058403b8f160ae418584070c0d00b63c58007057601043c582bb000e0a4a015c78b0576004c4e78007010e01cc5248a1f0bf20c1c01587cd005a1be40788039007616bc067898c80771e2c01a898d032e00441778c7880731e2c06c80e10b5e00d44c0402d8f16004c03989cf0576001c06d8a1f005a1f32015c0f10f1600ac4e782bb000e036c3e68607007200ec10b81dd03a22b6a01dca07032e195c0b288db11c100e630385d917fe2b845fd8bf703ae0afc5ed8bc30cae0432016c6070212065c00889ba80571e2c15d80070552273c37c80f10f9a266412a898d0aae0bbc1dc819f051e187c30980bf007500863c5800705760aa44e780210f4e001c35d878b0552207c30c85ab0c22187412882bb000e036c000840d0a3e0f441da87910f6a181c0cf828f05de1f02010c7af0f461eb43d9888f0f61004e3c580070b02160c2c280c90182004c019802101b600ac17a88c1047203c407e898c80571e2c00083830025008604b84ab00c1004e3c585850b060304064806903de004c04982c301be0af42e881cd0671004e3c5800701b6004c11c80350155004e00380af0471001e3c5802b000210b400982b9000e01ac02781ef0ae60f6400584b4800f1e2c0098001085a01ac1ef8021000e013c32781ef005a053c50f40078f16004c000842d005601ac15c83df000e00e452481b502f6053c28d8126807300e43c58013000210b4015806b0ae60ae41ef83d9000e013c1d880e903de02e403f8197117201ec05b8127060a020201cc78b00560ae40008013085a01ac2b983df07b2001c1a38197009e0e6c0f7807300f21f32015c78b005600dc001402d8f16000400983df03aa0b842168007006a13fc12680ad00ee0312015c0370f16004c000804f085a001c01680350f1600042168007005500b602780d70057065c0088c7480271e2c00084850f1600042168007006e273c01080130a7214dc2af8573000600ac2c48499036a065c0d687cc805700dc1f6802b07d6087c02c81b30095) (ReplayFast.packedGroup 4 0xecc15c85d9006600ac154804d0002103400a83d10cb2172c00e8da1059a235c01a8012803b000c00680070046036c3e6883b003a085c0458ae0802b1e2c0048033004604f402640138f160024019802300060004154804d081a008400a83d1075e196405d805880171e2c000800300260ae42b9800a802b1e2c004803306a9003e3c58003057217640118019000e1f340158001002615cc154800d05fe101c00581b50766151c32582cd00aa007c2d782ad002a003c02f401f8f16001c011800305720aa40268001081a00341268027011a18642d5801f07a1009e3e6804d030205f437840118f16001c001800d0046036c3e68011004e018401a824d005a02ca013c04b0f16001c006802301b61f340268035049a02cc00fc041002f16745144011800e000c006802301b61f34016860680131e2c00680070046036c3e6801100120184018824d00a21d0403182930c0d00263c5801100060034003802301b61f340158001009a002401a8031049a0144217804900c6181c4c080c30072011c65c8ce100ae2d42004c78b00220b84011802b0002000c00982a9009a103400680070b5e009c05a8009003e18b402d40098f16000c01380010022140c2588017001a001c011802b0b5e036c3e682b9055201342068009036a00fc0bc81fd0222))) (q (ReplayFast.packedGroup 2 0xebc01a8015057217640118019001a001c06d87cd003a0c4400d803b006e02245ef80050051002e3c580150006008c00583b3000e0aa4000840d001a004c0208024802b1e2c00180230016151c15c85d905ae00b400e40138046013400b801300060aa4026888f01e1004e3c580030046002400c800b0a8e) (q (ReplayFast.packedGroup 1 0xaa4002804b0012002c0fe863e8017008c0c740098f1605e4002803500a200f2002c78b00021214191802300060044007802d0f16000c004800b00c2) (ReplayFast.packedGroup 0 0x78b0002001c206804d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20859 : (runProg 6 (evenMask 217) (s20859,get4 s20859 0) p20859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h96 h103 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s20859 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5114 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z6120,Z1077,Z1077⟩,⟨Z2219,Z7128,Z2219,Z2219⟩,Z3512⟩,⟨⟨Z293,(R Z5306 u127 127),Z293,Z293⟩,⟨Z1339,Z6464,Z1339,Z1339⟩,⟨(R u121 Z2548 121),(R Z7544 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨Z620,(R (R Z5692 u112 112) u127 127),Z620,Z620⟩,⟨(R u96 Z1638 96),(R Z6790 u111 111),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2815 126),(R Z7764 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z879,Z5832,Z879,Z879⟩,⟨Z1859,(R Z6899 u116 116),Z1859,Z1859⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4897 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5171 u84 84) u127 127),Z35,Z35⟩,⟨Z1121,(R Z6224 u111 111),Z1121,Z1121⟩,⟨Z2259,Z7223,Z2259,Z2259⟩,Z3575⟩,⟨⟨Z387,(R Z5390 u112 112),Z387,Z387⟩,⟨Z1389,(R Z6560 u111 111),Z1389,Z1389⟩,⟨(R Z2612 u116 116),Z7588,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3881⟩,⟨⟨Z679,(R Z5725 u112 112),Z679,Z679⟩,⟨(R (R Z1706 u99 99) u101 101),Z6814,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u57 Z2941 57),(R (R (R Z7852 u111 111) u116 116) u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4819 u12 12) u76 76) u112 112)⟩,⟨⟨Z922,(R (R Z5852 u112 112) u127 127),Z922,Z922⟩,⟨(R u104 Z1966 104),Z6960,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5191 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z6304,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7322,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z459,(R Z5480 u127 127),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6700 u119 119),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2669,(R Z7619 u101 101),Z2669,Z2669⟩,(R (R (R Z4744 u12 12) u76 76) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5772 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z6842 u101 101),Z1752,Z1752⟩,(R u121 Z2960 121),(R (R (R Z4861 u12 12) u76 76) u112 112)⟩,⟨⟨Z975,Z5972,Z975,Z975⟩,⟨(R u121 Z2119 121),Z7055,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5268,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z6400 u119 119),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2417,(R Z7494 u99 99),Z2417,Z2417⟩,Z3733⟩,⟨⟨Z493,(R Z5580 u127 127),Z493,Z493⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6737,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2686,(R Z7710 u116 116),Z2686,Z2686⟩,(R (R (R Z4765 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5797 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R Z6881 u111 111) u116 116),Z1789,Z1789⟩,(R u121 Z3047 121),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨Z992,Z6036,Z992,Z992⟩,⟨Z2175,Z7087,Z2175,Z2175⟩,Z3427,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5135 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6148 u101 101),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z7155 u99 99) u111 111),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,Z3531⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5313,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1347,(R Z6488 u116 116),Z1347,Z1347⟩,⟨Z2563,(R Z7561 u111 111),Z2563,Z2563⟩,Z3830⟩,⟨⟨Z631,(R Z5697 u127 127),Z631,Z631⟩,⟨(R u96 Z1646 96),(R Z6799 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2826,(R (R Z7801 u99 99) u116 116),Z2826,Z2826⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨Z897,(R Z5838 u112 112),Z897,Z897⟩,⟨Z1879,Z6919,Z1879,Z1879⟩,(R u126 Z3207 126),(R (R (R Z4902 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5176 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z6244,Z1126,Z1126⟩,⟨Z2271,(R Z7255 u116 116),Z2271,Z2271⟩,Z3593⟩,⟨⟨(R u65 Z415 65),Z5408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z6580 u101 101),Z1394,Z1394⟩,⟨Z2623,Z7593,Z2623,Z2623⟩,(R (R (R Z4045 u12 12) u76 76) u127 127)⟩,⟨⟨Z685,Z5740,Z685,Z685⟩,⟨Z1724,Z6819,Z1724,Z1724⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z942,Z5858,Z942,Z942⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6978,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3319,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5196,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1205,(R Z6324 u99 99),Z1205,Z1205⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7367 u111 111),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3666⟩,⟨⟨Z472,Z5496,Z472,Z472⟩,⟨Z1485,Z6713,Z1485,Z1485⟩,⟨Z2674,(R (R Z7630 u111 111) u116 116),Z2674,Z2674⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5782 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z6854 u116 116),Z1756,Z1756⟩,(R u121 Z2964 121),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z979,Z5988,Z979,Z979⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,Z3378,(R (R Z5041 u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5276 u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1288,Z6412,Z1288,Z1288⟩,⟨(R u64 Z2464 64),(R Z7500 u119 119),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3754⟩,⟨⟨(R Z515 u12 12),(R Z5671 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),(R Z6746 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7738 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5806 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z6886,Z1820,Z1820⟩,(R u121 Z3060 121),(R (R (R Z4883 u12 12) u76 76) u112 112)⟩,⟨⟨Z1032,Z6052,Z1032,Z1032⟩,⟨Z2185,(R Z7093 u116 116),Z2185,Z2185⟩,Z3446,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5150 u84 84) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z6180,Z1105,Z1105⟩,⟨Z2244,Z7179,Z2244,Z2244⟩,Z3563⟩,⟨⟨(R u7 Z314 7),(R Z5366 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1365,(R Z6508 u99 99),Z1365,Z1365⟩,⟨(R Z2584 u58 58),(R Z7576 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3839⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5704 u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6805 u119 119),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2838,(R (R Z7815 u111 111) u116 116),Z2838,Z2838⟩,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z909,(R Z5844 u112 112),Z909,Z909⟩,⟨Z1924,Z6928,Z1924,Z1924⟩,(R u64 Z3219 64),(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5181 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z6260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2292 u76 76),(R (R Z7276 u99 99) u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),Z5428,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R Z6628 u119 119),Z1409,Z1409⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),(R Z7602 u111 111),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,(R Z4655 u112 112)⟩,⟨⟨Z693,(R Z5754 u112 112),Z693,Z693⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,(R u121 Z2952 121),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5868 u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u112 112),(R Z6998 u111 111),(R (R u104 (R Z2082 u72 72) 104) u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112)⟩,Z3328,Z4957⟩⟩,⟨⟨⟨Z141,Z5216,Z141,Z141⟩,⟨(R u57 Z1239 57),Z6352,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),Z7413,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨Z484,(R Z5508 u127 127),Z484,Z484⟩,⟨Z1497,Z6720,Z1497,Z1497⟩,⟨Z2678,(R Z7641 u116 116),Z2678,Z2678⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5788 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z6861 u116 116),Z1760,Z1760⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4869 u12 12) u76 76) u112 112)⟩,⟨⟨Z983,(R Z6004 u99 99),Z983,Z983⟩,⟨(R (R Z2159 u46 46) u58 58),Z7072,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5284 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1312 u58 58),(R Z6428 u101 101),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2515 57),Z7518,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3776⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5679 u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1574 u32 32),Z6754,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2770 u101 101),(R Z7745 u111 111),(R Z2770 u101 101),(R Z2770 u101 101)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5818 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6890,Z1827,Z1827⟩,Z3091,(R (R (R Z4887 u12 12) u76 76) u112 112)⟩,⟨⟨Z1058,Z6068,Z1058,Z1058⟩,⟨Z2189,Z7103,Z2189,Z2189⟩,Z3471,(R Z5090 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5159 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z6196,Z1114,Z1114⟩,⟨Z2250,Z7211,Z2250,Z2250⟩,Z3569⟩,⟨⟨(R u7 Z337 7),(R Z5381 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z6532 u119 119),Z1375,Z1375⟩,⟨(R Z2607 u116 116),Z7584,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3861⟩,⟨⟨Z653,(R Z5710 u112 112),Z653,Z653⟩,⟨(R u1 Z1666 1),Z6809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2887 64),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5848 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1961 104),(R Z6939 u99 99),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 (R u62 Z3265 62) 64),Z4923⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5186 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z6288 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z7297,Z2310,Z2310⟩,Z3644⟩,⟨⟨(R u65 Z431 65),(R Z5463 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R (R Z6652 u99 99) u119 119),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z7610 u116 116),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z702,(R Z5767 u127 127),Z702,Z702⟩,⟨Z1744,(R Z6837 u116 116),Z1744,Z1744⟩,(R u121 Z2956 121),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z971,Z5956,Z971,Z971⟩,⟨(R u57 Z2095 57),Z7039,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,Z4976⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5256,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1268 121),Z6372,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2402,(R Z7484 u116 116),Z2402,Z2402⟩,Z3715⟩,⟨⟨(R Z488 u76 76),Z5561,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1533 126),Z6733,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2682,(R Z7683 u116 116),Z2682,Z2682⟩,(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩,⟨⟨(R Z780 u12 12),Z5792,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1764,(R Z6870 u101 101),Z1764,Z1764⟩,(R u57 Z3032 57),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z987,(R Z6024 u116 116),Z987,Z987⟩,⟨Z2164,Z7083,Z2164,Z2164⟩,Z3413,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5297 u112 112) u127 127),Z268,Z268⟩,⟨Z1322,(R Z6448 u119 119),Z1322,Z1322⟩,⟨(R u121 Z2541 121),(R Z7537 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨Z605,(R Z5687 u112 112),Z605,Z605⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6764,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2807 126),(R (R Z7752 u99 99) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5827 u127 127),Z864,Z864⟩,⟨Z1834,(R Z6894 u99 99),Z1834,Z1834⟩,(R Z3120 u128 128),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6100 u119 119),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2200,(R Z7116 u116 116),Z2200,Z2200⟩,Z3501,(R Z5106 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5131 u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z6124,Z1079,Z1079⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z7134 u111 111),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3517⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5307,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1340,(R Z6468 u99 99),Z1340,Z1340⟩,⟨(R u121 Z2550 121),(R Z7548 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3822⟩,⟨⟨Z621,Z5693,Z621,Z621⟩,⟨(R u96 Z1640 96),Z6793,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2816 126),(R (R Z7768 u116 116) u119 119),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5834 u127 127),Z882,Z882⟩,⟨(R u104 Z1862 104),(R Z6900 u119 119),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 Z3197 126),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5172 u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z6232 u119 119),Z1123,Z1123⟩,⟨(R Z2264 u12 12),(R Z7224 u111 111),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3581⟩,⟨⟨(R u1 Z389 1),(R Z5396 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z6564 u116 116),Z1390,Z1390⟩,⟨Z2613,Z7589,Z2613,Z2613⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z680,(R Z5735 u112 112),Z680,Z680⟩,⟨Z1712,(R Z6815 u111 111),Z1712,Z1712⟩,(R u57 Z2945 57),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z926,Z5854,Z926,Z926⟩,⟨Z1968,Z6961,Z1968,Z1968⟩,(R u64 (R u62 Z3278 62) 64),Z4937⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5192 u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z6308,Z1182,Z1182⟩,⟨(R (R Z2342 u101 101) u111 111),Z7328,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3661⟩,⟨⟨Z460,(R Z5481 u112 112),Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6704 u111 111) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2670,(R (R Z7621 u101 101) u116 116),Z2670,Z2670⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5773 u112 112) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z6845 u111 111),Z1753,Z1753⟩,(R u121 Z2961 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z976,Z5976,Z976,Z976⟩,⟨(R u121 Z2121 121),Z7057,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373,Z5032⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5270 u112 112),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1279 121),Z6404,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2425 u39 39),Z7497,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3737⟩,⟨⟨Z509,(R Z5583 u127 127),Z509,Z509⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6739,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2719,(R (R Z7716 u99 99) u116 116),Z2719,Z2719⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5799 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u39 39),(R (R Z6883 u116 116) u119 119),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u121 Z3048 121),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨Z994,Z6040,Z994,Z994⟩,⟨Z2177,(R Z7088 u99 99),Z2177,Z2177⟩,Z3428,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5136 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6168 u119 119),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z7167 u111 111),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3545⟩,⟨⟨(R Z298 u69 69),(R Z5320 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1349,(R Z6492 u119 119),Z1349,Z1349⟩,⟨Z2576,(R Z7562 u116 116),Z2576,Z2576⟩,Z3833⟩,⟨⟨Z635,Z5698,Z635,Z635⟩,⟨(R u96 Z1649 96),Z6802,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2827,(R (R Z7806 u101 101) u116 116),Z2827,Z2827⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5840 u112 112),Z899,Z899⟩,⟨(R Z1893 u39 39),Z6922,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3208 126),(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z6248,Z1127,Z1127⟩,⟨Z2276,(R Z7256 u119 119),Z2276,Z2276⟩,Z3608⟩,⟨⟨(R u65 Z418 65),(R Z5414 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1396,(R Z6592 u111 111),Z1396,Z1396⟩,⟨Z2632,(R Z7594 u111 111),Z2632,Z2632⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨Z689,Z5744,Z689,Z689⟩,⟨Z1726,(R Z6827 u116 116),Z1726,Z1726⟩,(R u121 Z2949 121),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z943,Z5860,Z943,Z943⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6980 u116 116),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3320,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u32 32),(R Z6328 u101 101),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u126 Z2380 126),(R Z7375 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3671⟩,⟨⟨Z473,(R Z5502 u127 127),Z473,Z473⟩,⟨Z1487,Z6715,Z1487,Z1487⟩,⟨Z2675,(R (R Z7631 u111 111) u119 119),Z2675,Z2675⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z720 7),Z5783,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z6856 u99 99),Z1757,Z1757⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z980,Z5992,Z980,Z980⟩,⟨Z2145,(R Z7066 u116 116),Z2145,Z2145⟩,Z3382,Z5044⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5278 u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1302,Z6416,Z1302,Z1302⟩,⟨Z2507,Z7508,Z2507,Z2507⟩,Z3756⟩,⟨⟨(R Z518 u12 12),Z5672,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,Z6750,Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7739 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5810 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z6887,Z1821,Z1821⟩,(R Z3069 u127 127),(R (R (R Z4884 u12 12) u76 76) u112 112)⟩,⟨⟨Z1044,Z6056,Z1044,Z1044⟩,⟨Z2186,Z7096,Z2186,Z2186⟩,Z3447,(R (R Z5072 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5151 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z6184,Z1106,Z1106⟩,⟨Z2245,(R Z7185 u111 111),Z2245,Z2245⟩,Z3564⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5372 u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1369,(R Z6512 u101 101),Z1369,Z1369⟩,⟨(R (R Z2585 u54 54) u58 58),Z7578,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3840⟩,⟨⟨(R Z650 u69 69),Z5705,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6806,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2840,(R (R Z7827 u99 99) u111 111),Z2840,Z2840⟩,(R (R (R Z4806 u12 12) u76 76) u112 112)⟩,⟨⟨Z910,(R Z5845 u112 112),Z910,Z910⟩,⟨Z1931,Z6932,Z1931,Z1931⟩,(R u64 Z3220 64),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5182 u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z6268 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7288 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3632⟩,⟨⟨(R u65 Z427 65),(R Z5453 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z6632 u99 99) u101 101),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7603 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,(R Z4707 u127 127)⟩,⟨⟨Z696,Z5758,Z696,Z696⟩,⟨Z1740,(R Z6832 u99 99),Z1740,Z1740⟩,(R u121 Z2953 121),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5870 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2083,(R Z7000 u119 119),Z2083,Z2083⟩,Z3341,(R Z4959 u112 112)⟩⟩,⟨⟨⟨Z157,Z5219,Z157,Z157⟩,⟨(R u57 Z1242 57),Z6356,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R Z7420 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z485,Z5533,Z485,Z485⟩,⟨Z1498,Z6721,Z1498,Z1498⟩,⟨Z2679,(R Z7650 u116 116),Z2679,Z2679⟩,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨Z758,(R Z5789 u112 112),Z758,Z758⟩,⟨Z1761,(R Z6865 u99 99),Z1761,Z1761⟩,Z3018,(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z984,(R Z6008 u101 101),Z984,Z984⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7075 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5285 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6436,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7520 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5680 u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1577 u32 32),(R Z6757 u99 99),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2800 126),(R Z7746 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5820 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z6891,Z1828,Z1828⟩,Z3107,(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127)⟩,⟨⟨Z1067,(R Z6080 u101 101),Z1067,Z1067⟩,⟨Z2194,(R Z7104 u111 111),Z2194,Z2194⟩,Z3472,(R Z5093 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5164 u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z6200,Z1115,Z1115⟩,⟨Z2253,Z7216,Z2253,Z2253⟩,Z3570⟩,⟨⟨(R u7 Z339 7),Z5382,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z6536,Z1376,Z1376⟩,⟨(R Z2608 u116 116),(R Z7585 u111 111),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3866⟩,⟨⟨Z654,(R Z5716 u127 127),Z654,Z654⟩,⟨(R u1 Z1672 1),Z6810,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2920 104),(R (R (R Z7840 u101 101) u111 111) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4810 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),(R (R Z5849 u112 112) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1962 104),Z6942,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 (R u62 Z3266 62) 64),Z4926⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5187 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R Z6292 u119 119),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7300 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z436,(R Z5466 u112 112),Z436,Z436⟩,⟨(R u96 Z1433 96),(R (R Z6664 u101 101) u111 111),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z7614 u99 99),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z703,(R Z5769 u112 112),Z703,Z703⟩,⟨Z1746,Z6839,Z1746,Z1746⟩,(R u121 Z2957 121),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z972,Z5960,Z972,Z972⟩,⟨(R u121 Z2112 121),Z7049,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355,Z5018⟩⟩,⟨⟨⟨Z164,(R Z5257 u127 127),Z164,Z164⟩,⟨(R u121 Z1270 121),(R Z6376 u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,(R (R Z7486 u111 111) u116 116),Z2404,Z2404⟩,Z3722⟩,⟨⟨(R Z489 u76 76),Z5562,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1535 126),Z6734,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2683,(R (R Z7685 u111 111) u116 116),Z2683,Z2683⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),Z5793,(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1773,(R (R Z6872 u101 101) u116 116),Z1773,Z1773⟩,(R u57 Z3033 57),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z988,(R Z6028 u119 119),Z988,Z988⟩,⟨Z2166,Z7084,Z2166,Z2166⟩,Z3422,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z269,Z5303,Z269,Z269⟩,⟨Z1328,Z6452,Z1328,Z1328⟩,⟨(R u121 Z2542 121),(R Z7540 u101 101),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z606,(R Z5689 u112 112),Z606,Z606⟩,⟨(R u96 Z1633 96),Z6769,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2809 126),(R (R Z7753 u99 99) u119 119),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z866,Z5828,Z866,Z866⟩,⟨Z1838,(R Z6895 u101 101),Z1838,Z1838⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z1074 u69 69),Z6104,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2206,Z7119,Z2206,Z2206⟩,Z3503,(R Z5107 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5132 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z6128,Z1082,Z1082⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z7136 u119 119),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,Z3519⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5308,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,(R Z6472 u101 101),Z1341,Z1341⟩,⟨(R u121 Z2551 121),(R (R Z7550 u99 99) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩,⟨⟨Z623,Z5695,Z623,Z623⟩,⟨(R u96 Z1643 96),Z6795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2818 126),(R Z7792 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z885,(R Z5836 u127 127),Z885,Z885⟩,⟨(R (R Z1868 u99 99) u116 116),Z6901,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u126 Z3198 126),(R (R (R Z4900 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5173 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z6236,Z1124,Z1124⟩,⟨(R Z2265 u12 12),(R Z7225 u116 116),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3585⟩,⟨⟨(R u1 Z392 1),(R Z5401 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z6568 u119 119),Z1391,Z1391⟩,⟨Z2619,(R Z7590 u99 99),Z2619,Z2619⟩,(R (R Z4009 u12 12) u76 76)⟩,⟨⟨Z682,(R Z5736 u112 112),Z682,Z682⟩,⟨Z1715,(R Z6816 u116 116),Z1715,Z1715⟩,(R u57 Z2946 57),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨Z938,Z5855,Z938,Z938⟩,⟨Z1969,Z6967,Z1969,Z1969⟩,Z3317,Z4941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5193,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z6312,Z1195,Z1195⟩,⟨(R (R Z2345 u101 101) u111 111),Z7354,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3663⟩,⟨⟨(R Z461 u12 12),(R Z5492 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6708 u111 111) u119 119),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2672,(R Z7627 u111 111),Z2672,Z2672⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5779,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z6846 u116 116),Z1754,Z1754⟩,(R u121 Z2962 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z977,Z5980,Z977,Z977⟩,⟨(R u121 Z2123 121),Z7058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5271,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1280 121),Z6408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u39 39),(R Z7498 u111 111),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3738⟩,⟨⟨Z512,(R Z5662 u127 127),Z512,Z512⟩,⟨(R u126 Z1544 126),Z6744,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2731,(R Z7719 u101 101),Z2731,Z2731⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5800 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u39 39),Z6884,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u121 Z3058 121),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨Z1023,Z6044,Z1023,Z1023⟩,⟨Z2180,Z7091,Z2180,Z2180⟩,Z3430,(R Z5069 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5137 u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6172,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2242,(R Z7168 u116 116),Z2242,Z2242⟩,Z3546⟩,⟨⟨(R u7 Z304 7),Z5321,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,Z6496,Z1358,Z1358⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7566 u116 116) u119 119),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5700,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6803 u111 111),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2830,(R Z7812 u111 111),Z2830,Z2830⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5841 u112 112),Z907,Z907⟩,⟨(R Z1894 u39 39),Z6923,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3209 126),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5178 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z6252,Z1128,Z1128⟩,⟨Z2282,(R Z7262 u111 111),Z2282,Z2282⟩,Z3610⟩,⟨⟨(R u65 Z421 65),(R Z5417 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,(R Z6596 u116 116),Z1398,Z1398⟩,⟨Z2634,(R Z7595 u116 116),Z2634,Z2634⟩,Z4105⟩,⟨⟨Z691,(R Z5751 u127 127),Z691,Z691⟩,⟨Z1729,(R Z6828 u119 119),Z1729,Z1729⟩,(R u121 Z2950 121),(R (R (R Z4842 u12 12) u76 76) u112 112)⟩,⟨⟨Z958,(R Z5861 u127 127),Z958,Z958⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6988,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z3322,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5212,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1223 96),(R Z6340 u111 111),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u126 Z2382 126),(R Z7393 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3674⟩,⟨⟨Z476,(R Z5505 u127 127),Z476,Z476⟩,⟨Z1495,Z6716,Z1495,Z1495⟩,⟨Z2676,(R (R Z7632 u116 116) u119 119),Z2676,Z2676⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5785 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z6859,Z1758,Z1758⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨Z981,Z5996,Z981,Z981⟩,⟨Z2151,Z7068,Z2151,Z2151⟩,Z3384,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5279,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6420,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R Z7510 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z519,(R Z5673 u112 112),Z519,Z519⟩,⟨Z1564,Z6751,Z1564,Z1564⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7740 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5815 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6888,Z1822,Z1822⟩,Z3071,(R (R (R Z4885 u12 12) u76 76) u112 112)⟩,⟨⟨Z1046,Z6060,Z1046,Z1046⟩,⟨Z2187,Z7097,Z2187,Z2187⟩,Z3469,(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5156 u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z6188,Z1108,Z1108⟩,⟨Z2247,Z7202,Z2247,Z2247⟩,Z3566⟩,⟨⟨(R u7 Z335 7),(R Z5375 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z6524 u111 111),Z1372,Z1372⟩,⟨(R (R Z2586 u54 54) u58 58),Z7579,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3841⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5706 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1659,Z6807,Z1659,Z1659⟩,⟨(R Z2851 u39 39),(R (R Z7828 u99 99) u116 116),(R Z2851 u39 39),(R Z2851 u39 39)⟩,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R (R Z5846 u112 112) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6933,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u64 Z3221 64),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5183 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z6272 u101 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7293,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3633⟩,⟨⟨(R u65 Z428 65),(R Z5457 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1421 96),(R (R Z6644 u99 99) u111 111),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),(R Z7605 u99 99),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z699,(R Z5760 u127 127),Z699,Z699⟩,⟨Z1741,Z6835,Z1741,Z1741⟩,(R u121 Z2954 121),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5871 u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R Z7014 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,Z4970⟩⟩,⟨⟨⟨Z160,Z5225,Z160,Z160⟩,⟨(R u57 Z1248 57),Z6360,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2394 126),(R Z7421 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨Z486,Z5553,Z486,Z486⟩,⟨Z1499,(R Z6729 u116 116),Z1499,Z1499⟩,⟨Z2680,(R Z7651 u119 119),Z2680,Z2680⟩,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨Z773,Z5790,Z773,Z773⟩,⟨Z1762,(R (R Z6866 u99 99) u111 111),Z1762,Z1762⟩,(R u57 Z3022 57),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z985,Z6016,Z985,Z985⟩,⟨(R (R Z2162 u46 46) u58 58),Z7078,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3390,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6440 u111 111),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2535 121),(R Z7529 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5682,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1578 u32 32),Z6760,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2803 126),(R (R Z7748 u99 99) u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5821 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z6892,Z1832,Z1832⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6092 u111 111),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2196,(R Z7105 u116 116),Z2196,Z2196⟩,Z3488,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5167 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R Z6208 u99 99),Z1118,Z1118⟩,⟨Z2254,Z7217,Z2254,Z2254⟩,Z3572⟩,⟨⟨(R u7 Z340 7),(R Z5383 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z6544 u99 99),Z1384,Z1384⟩,⟨(R Z2610 u116 116),(R Z7586 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3868⟩,⟨⟨Z657,(R Z5718 u112 112),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z6811 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R Z7849 u111 111) u116 116),(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z5850 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 Z1963 104),Z6955,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 (R u62 Z3267 62) 64),Z4929⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5189 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z6296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7303,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z440,(R Z5472 u127 127),Z440,Z440⟩,⟨Z1459,(R (R Z6668 u101 101) u116 116),Z1459,Z1459⟩,⟨Z2667,(R (R Z7615 u99 99) u111 111),Z2667,Z2667⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z704,(R Z5770 u112 112),Z704,Z704⟩,⟨Z1749,Z6840,Z1749,Z1749⟩,(R u121 Z2958 121),(R (R (R Z4858 u12 12) u76 76) u127 127)⟩,⟨⟨Z973,Z5964,Z973,Z973⟩,⟨(R u121 Z2115 121),(R Z7050 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357,(R Z5022 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5265,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u121 Z1271 121),(R Z6380 u101 101),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2407,Z7490,Z2407,Z2407⟩,Z3725⟩,⟨⟨(R Z490 u76 76),(R Z5565 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1536 126),Z6735,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2684,(R Z7695 u116 116),Z2684,Z2684⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨Z811,(R Z5795 u127 127),Z811,Z811⟩,⟨(R Z1787 u39 39),(R Z6878 u111 111),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z3034 57),(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨Z989,Z6030,Z989,Z989⟩,⟨Z2167,Z7085,Z2167,Z2167⟩,Z3424,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z270,Z5304,Z270,Z270⟩,⟨Z1336,Z6456,Z1336,Z1336⟩,⟨(R u121 Z2544 121),Z7542,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩,⟨⟨Z609,(R Z5690 u112 112),Z609,Z609⟩,⟨(R u96 Z1635 96),(R Z6777 u116 116),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2812 126),(R (R Z7756 u101 101) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z875,Z5829,Z875,Z875⟩,⟨(R u104 Z1855 104),Z6897,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6108,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2207,Z7124,Z2207,Z2207⟩,Z3505,(R Z5110 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5133 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z6136,Z1088,Z1088⟩,⟨(R Z2238 u111 111),(R Z7143 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3524⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5311 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1346,(R Z6484 u111 111),Z1346,Z1346⟩,⟨Z2556,(R (R Z7554 u101 101) u111 111),Z2556,Z2556⟩,Z3824⟩,⟨⟨Z625,Z5696,Z625,Z625⟩,⟨(R u96 Z1644 96),Z6796,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2821,(R Z7799 u99 99),Z2821,Z2821⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z895,(R Z5837 u127 127),Z895,Z895⟩,⟨Z1876,Z6918,Z1876,Z1876⟩,(R u126 Z3199 126),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5174 u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z6240,Z1125,Z1125⟩,⟨Z2270,(R Z7254 u111 111),Z2270,Z2270⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R Z5402 u112 112) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z6576 u99 99),Z1393,Z1393⟩,⟨Z2620,(R Z7591 u101 101),Z2620,Z2620⟩,(R (R (R Z4023 u12 12) u76 76) u112 112)⟩,⟨⟨Z683,(R (R Z5737 u112 112) u127 127),Z683,Z683⟩,⟨Z1723,(R Z6817 u119 119),Z1723,Z1723⟩,(R u57 Z2947 57),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5856 u127 127),Z940,Z940⟩,⟨(R Z1975 u101 101),(R Z6969 u116 116),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3318,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5194,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u32 32),Z6316,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2346 u101 101),(R Z7355 u99 99),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3665⟩,⟨⟨(R Z462 u12 12),(R (R Z5493 u112 112) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,(R (R Z6712 u116 116) u119 119),Z1484,Z1484⟩,⟨Z2673,(R Z7628 u116 116),Z2673,Z2673⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z5780,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z6847 u119 119),Z1755,Z1755⟩,(R u121 Z2963 121),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z978,Z5984,Z978,Z978⟩,⟨(R u121 Z2125 121),(R Z7061 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3376,(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5274,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1282,Z6410,Z1282,Z1282⟩,⟨Z2461,(R Z7499 u116 116),Z2461,Z2461⟩,Z3739⟩,⟨⟨(R Z514 u12 12),(R Z5665 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1545 126),(R Z6745 u111 111),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2735,(R Z7728 u116 116),Z2735,Z2735⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5801 u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6885,Z1818,Z1818⟩,(R u121 Z3059 121),(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨Z1030,Z6048,Z1030,Z1030⟩,⟨Z2183,(R Z7092 u111 111),Z2183,Z2183⟩,Z3443,(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5148 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z6176,Z1103,Z1103⟩,⟨Z2243,(R (R Z7170 u111 111) u116 116),Z2243,Z2243⟩,Z3547⟩,⟨⟨(R u7 Z305 7),(R Z5362 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1363,Z6500,Z1363,Z1363⟩,⟨(R (R Z2582 u54 54) u58 58),Z7568,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5701 u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z6804 u116 116),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2836,(R Z7813 u116 116),Z2836,Z2836⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z908,(R (R Z5842 u112 112) u127 127),Z908,Z908⟩,⟨(R Z1897 u39 39),(R Z6925 u99 99),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R (R u126 Z3210 126) u128 128),(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5180 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z6256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7263 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),Z5421,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1403,(R Z6600 u119 119),Z1403,Z1403⟩,⟨Z2635,(R Z7596 u119 119),Z2635,Z2635⟩,Z4633⟩,⟨⟨Z692,(R Z5752 u127 127),Z692,Z692⟩,⟨Z1734,Z6829,Z1734,Z1734⟩,(R u121 Z2951 121),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5862 u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 Z2068 104),(R Z6990 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3326,Z4956⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5215 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z6348 u119 119),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2384 126),Z7407,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩,⟨⟨Z483,(R Z5507 u127 127),Z483,Z483⟩,⟨Z1496,Z6718,Z1496,Z1496⟩,⟨Z2677,Z7639,Z2677,Z2677⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5787 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z6860 u111 111),Z1759,Z1759⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z982,Z6000,Z982,Z982⟩,⟨(R (R Z2157 u46 46) u58 58),Z7069,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385,(R Z5057 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5280,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6424 u99 99),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z7515 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5678,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1566,Z6753,Z1566,Z1566⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z7742 u101 101),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,(R (R (R Z4777 u12 12) u76 76) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5817 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6889,Z1826,Z1826⟩,(R u64 Z3088 64),(R (R (R Z4886 u12 12) u76 76) u112 112)⟩,⟨⟨Z1049,Z6064,Z1049,Z1049⟩,⟨Z2188,(R Z7100 u99 99),Z2188,Z2188⟩,Z3470,(R Z5076 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5158 u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z6192,Z1109,Z1109⟩,⟨Z2248,Z7204,Z2248,Z2248⟩,Z3568⟩,⟨⟨(R u7 Z336 7),Z5376,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z6528 u116 116),Z1373,Z1373⟩,⟨Z2605,(R Z7581 u99 99),Z2605,Z2605⟩,Z3854⟩,⟨⟨Z652,(R Z5707 u127 127),Z652,Z652⟩,⟨(R u1 Z1663 1),Z6808,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2878,(R (R (R Z7830 u99 99) u111 111) u116 116),Z2878,Z2878⟩,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),(R Z5847 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6936,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3231,Z4921⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5185 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z6284 u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z7294,Z2295,Z2295⟩,Z3642⟩,⟨⟨(R u65 Z430 65),Z5461,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R (R Z6648 u99 99) u116 116),Z1424,Z1424⟩,⟨(R (R Z2663 u99 99) u116 116),Z7608,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z701,(R Z5761 u112 112),Z701,Z701⟩,⟨Z1743,(R Z6836 u111 111),Z1743,Z1743⟩,(R u121 Z2955 121),(R (R (R Z4852 u12 12) u76 76) u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5872 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2089 57),(R Z7032 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,Z4971⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5229,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1265 121),Z6364,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2396 u112 112),(R (R Z7477 u101 101) u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3713⟩,⟨⟨(R Z487 u76 76),Z5556,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6732,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2681,(R Z7674 u101 101),Z2681,Z2681⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5791,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1763,(R (R Z6867 u99 99) u116 116),Z1763,Z1763⟩,(R u57 Z3031 57),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z986,(R Z6020 u111 111),Z986,Z986⟩,⟨Z2163,Z7082,Z2163,Z2163⟩,Z3412,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5292 u112 112),Z267,Z267⟩,⟨Z1316,(R Z6444 u116 116),Z1316,Z1316⟩,⟨(R u121 Z2538 121),Z7535,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨Z599,(R Z5686 u127 127),Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z6762 u116 116),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2806 126),(R (R Z7751 u99 99) u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨Z859,(R (R Z5822 u112 112) u127 127),Z859,Z859⟩,⟨Z1833,Z6893,Z1833,Z1833⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6096 u116 116),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2198,Z7107,Z2198,Z2198⟩,Z3498,(R Z5100 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5168 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1119,(R Z6212 u101 101),Z1119,Z1119⟩,⟨Z2256,(R Z7220 u99 99),Z2256,Z2256⟩,Z3574⟩,⟨⟨(R u7 Z342 7),(R Z5389 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R Z6548 u101 101),Z1387,Z1387⟩,⟨Z2611,(R Z7587 u119 119),Z2611,Z2611⟩,Z3875⟩,⟨⟨Z663,(R Z5724 u127 127),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z6812 u101 101),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2940 57),(R (R Z7851 u116 116) u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨Z917,(R (R Z5851 u112 112) u127 127),Z917,Z917⟩,⟨(R u104 Z1965 104),(R Z6957 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u64 (R u62 Z3275 62) 64),Z4931⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5190 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z6300,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7316,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3649⟩,⟨⟨Z450,(R Z5474 u112 112),Z450,Z450⟩,⟨Z1461,(R (R Z6672 u101 101) u119 119),Z1461,Z1461⟩,⟨Z2668,(R (R Z7616 u99 99) u116 116),Z2668,Z2668⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5771 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z6841 u99 99),Z1750,Z1750⟩,(R u121 Z2959 121),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z974,Z5968,Z974,Z974⟩,⟨(R u121 Z2117 121),Z7054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359,Z5026⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5266,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1274 121),(R Z6392 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2413,Z7491,Z2413,Z2413⟩,Z3732⟩,⟨⟨(R Z492 u76 76),Z5577,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6736,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2685,(R Z7703 u116 116),Z2685,Z2685⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5796 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),(R Z6879 u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z3046 121),(R (R (R Z4876 u12 12) u76 76) u112 112)⟩,⟨⟨Z990,Z6032,Z990,Z990⟩,⟨Z2173,Z7086,Z2173,Z2173⟩,Z3425,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨Z272,Z5305,Z272,Z272⟩,⟨Z1337,Z6460,Z1337,Z1337⟩,⟨(R u121 Z2547 121),(R Z7543 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨Z615,(R Z5691 u112 112),Z615,Z615⟩,⟨(R u96 Z1637 96),Z6783,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2813 126),(R (R Z7757 u101 101) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4792 u12 12) u76 76) u112 112)⟩,⟨⟨Z877,(R Z5831 u127 127),Z877,Z877⟩,⟨(R u104 Z1857 104),(R Z6898 u111 111),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨Z1076,Z6112,Z1076,Z1076⟩,⟨Z2210,(R Z7126 u116 116),Z2210,Z2210⟩,Z3509,(R Z5111 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20859 ok20859)
