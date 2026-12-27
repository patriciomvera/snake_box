import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874328) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 936830095480979476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 7969849224932702535736) (lf 110514274869385) (lf 110514274869385)) (lf 140203773485287)) (node (node (lf 1155085) (lf 136351656099880) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 936853185225162814) (lf 103915460059301) (lf 103915460059301)) (lf 6375989323) (lf 3293463)) (node (node (lf 83417800140907063963435012) (lf 1117021362528796724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366442524820) (lf 792710507210866700) (lf 103366442524820) (lf 103366442524820)) (lf 14430036119) (lf 3178833)) (node (node (lf 1279039888305635348) (lf 8634031099575349706824) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019321196232862) (lf 972862188887408666) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 6913040483) (lf 94567328481320))) (node (node (node (lf 1335431) (lf 136353803845656) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1071939183813967894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 999900279326097464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 203416228479026)) (node (node (lf 385035) (lf 1053962166686400552) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 999917873659625560) (lf 1433647) (lf 1433647)) (lf 5436465225) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 136355549462582) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 6789122476433113088020) (lf 105015642742935) (lf 105015642742935)) (lf 136903762043081) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 1144040762880344140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 7010510435711887654948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808136231) (lf 2080903))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1071944681372106784) (lf 57728185999399) (lf 57728185999399)) (lf 42336231399437) (lf 1810621)) (node (node (lf 7600842271574581133446) (lf 128654404042796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 7674512144379207122956) (lf 12819226795) (lf 12819226795)) (lf 5839167571) (lf 3424565)) (node (node (lf 31338296188951) (lf 116561923440716) (lf 31338296188951) (lf 31338296188951)) (node (lf 1531963) (lf 7969885233938512265236) (lf 1531963) (lf 1531963)) (lf 122060556427466) (lf 3309929)) (node (node (lf 10671579287) (lf 1117018066544001114) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 7674728330355460833316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1630363545429098570) (lf 131956831510630))) (node (node (node (lf 1630343) (lf 1117018062383251484) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 999890385868931110) (lf 129205167055019) (lf 129205167055019)) (lf 114912724033677) (lf 3326221)) (node (node (lf 14027071633) (lf 17047126068) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 6272613637970259607564) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120960574849172) (lf 3342661)) (node (node (lf 120407060603027) (lf 128658162139236) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 828744801788035094) (lf 12685058221) (lf 12685058221)) (lf 122610245099679) (lf 3506547)) (node (node (lf 10805821584) (lf 666609719791747084) (lf 10805821584) (lf 10805821584)) (node (lf 8486466154191170060422) (lf 7969849215037097885734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676941) (lf 116553870016536)))) (node (node (node (node (lf 155659) (lf 918844280247222296) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 720658412878430230) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 7674737348549831868472) (lf 114912455598217) (lf 114912455598217)) (lf 9372026984762365821102)) (node (node (lf 81000833945388945089052676) (lf 14227767336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 972885280779075652) (lf 130303739125901) (lf 130303739125901)) (lf 7449862223) (lf 3162395)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 7969822179145682452492) (lf 1499191) (lf 1499191)) (lf 48934106603593) (lf 3342673)) (node (node (lf 103914386186389) (lf 1144031966518755400) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 738678306798600224) (lf 4765294659) (lf 4765294659)) (lf 1603338648727339076) (lf 16644137000))) (node (node (node (lf 1597579) (lf 136354877718552) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 936833394015862810) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 972885278631592004) (lf 120410282221763) (lf 120410282221763)) (lf 2039991)) (node (node (lf 1187979) (lf 139653278367784) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 5534689831825006821388) (lf 7449485359) (lf 7449485359)) (lf 132505178595533) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 1117004870256787514) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855785096552431766) (lf 7674566191972782178324) (lf 855785096552431766) (lf 855785096552431766)) (lf 136354006221012) (lf 3211615)) (node (node (lf 4228128799) (lf 1144031967324061780) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 765702103586127908) (lf 125907571876035) (lf 125907571876035)) (lf 131407143297191) (lf 981894679258415176))) (node (node (node (lf 10000375941) (lf 1116992773615435804) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 891802895300214820) (lf 57728186064937) (lf 57728186064937)) (lf 1495237412451287052) (lf 17114587327)) (node (node (lf 5435957261) (lf 1144026467081486380) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 8781316788803793485836) (lf 16040583343) (lf 16040583343)) (lf 48933972254741) (lf 3408183)) (node (node (lf 48930482233365) (lf 117661971955796) (lf 48930482233365) (lf 48930482233365)) (node (lf 105016045559979) (lf 6789095455934860443670) (lf 105016045559979) (lf 105016045559979)) (lf 122060489179290) (lf 3457387)) (node (node (lf 14966579351) (lf 136355549757530) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 6789167522324991524902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857723322570) (lf 85764591550488))) (node (node (node (lf 109960357789828) (lf 136355549249564) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913991695816810634) (lf 936842190108885034) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 8707854109071898132676) (lf 3260687)) (node (node (lf 1543675923) (lf 1144026467618357300) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 7305631306099873546252) (lf 3959857203) (lf 3959857203)) (lf 52232775720983) (lf 3260743)) (node (node (lf 120409073901723) (lf 128658296356966) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 6125039693076896153626) (lf 1564735) (lf 1564735)) (lf 1144036915530088606) (lf 3187075)) (node (node (lf 2885984291) (lf 747674513084563468) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7969930279830390702118) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 17045979160)))) (node (node (node (node (lf 548883) (lf 954875276826345496) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 792716006916489238) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7969930299079227113608) (lf 8781541992974418231352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507191877809)) (node (node (lf 112711552835717) (lf 2080808) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 972886380290703430) (lf 103915460010125) (lf 103915460010125)) (lf 16040730831) (lf 3326235)) (node (node (lf 117110136283269) (lf 1144024268729286710) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 6272586620770541846548) (lf 34638307581975) (lf 34638307581975)) (lf 48934106505241) (lf 3490133)) (node (node (lf 103914654638221) (lf 1117019164847685704) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 6789194540624220913696) (lf 13624713411) (lf 13624713411)) (lf 15839568036) (lf 1035927979182309430))) (node (node (node (lf 7158066364012550996100) (lf 810733698323644444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 792721504474628128) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8043708269824413548682) (lf 1892567)) (node (node (lf 1302667) (lf 16644964392) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 6124985642184786214924) (lf 4228243495) (lf 4228243495)) (lf 132505178579089) (lf 3244331)) (node (node (lf 819742003734659206) (lf 1117019163908161594) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772715033) (lf 8191093040436098662420) (lf 31339772715033) (lf 31339772715033)) (lf 52232909840411) (lf 3514795)) (node (node (lf 6375596059) (lf 136355549708372) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 7010591500505180471332) (lf 125907840344261) (lf 125907840344261)) (lf 57731273498665) (lf 136353670062164))) (node (node (node (lf 13221666949) (lf 16107405340) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 792724803009511462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 130306155323595) (lf 3227907)) (node (node (lf 9731940489) (lf 1117021361991925804) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 6272586616372495335436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1531272257522401300) (lf 3277119)) (node (node (lf 1269787) (lf 16107864148) (lf 1269787) (lf 1269787)) (node (lf 104466222637226) (lf 6789140491931134230550) (lf 104466222637226) (lf 104466222637226)) (lf 14832804045) (lf 3260783)) (node (node (lf 2214846493) (lf 1117021365750022244) (lf 2214846493) (lf 2214846493)) (node (lf 98531217785703672605851654) (lf 7231952430489609371686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857655943338) (lf 963856087935844376))) (node (node (node (lf 106507) (lf 136350984929320) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 882806691161735224) (lf 26941055131685) (lf 26941055131685)) (lf 8707854107422429315212) (lf 3195157)) (node (node (lf 10403094675) (lf 8634031088580233429044) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 7969732107153134878732) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 12617996333166656897046) (lf 3195211)) (node (node (lf 8043618172539944263818) (lf 17047568490) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 7231844337501482516506) (lf 105015911309487) (lf 105015911309487)) (lf 6376071249) (lf 85771235328007)) (node (node (lf 11476983971) (lf 76974941601804) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 828755796904312874) (lf 57729796874311) (lf 57729796874311)) (lf 132507192090855) (lf 136351521865752)))) (node (node (node (node (lf 1204357) (lf 1026937269984591896) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 936831194992607254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211803272) (lf 8191291218610912624696) (lf 972891882211803272) (lf 972891882211803272)) (lf 1085498367919390896)) (node (node (lf 7527046280383705464964) (lf 136353669611560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 936859782294929482) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14966972615) (lf 3244321)) (node (node (lf 954862087049461892) (lf 1117012566569861174) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 7305604288900155785236) (lf 105015777091735) (lf 105015777091735)) (lf 5973286937) (lf 3424599)) (node (node (lf 8117288054694580748428) (lf 1117009269511323724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530505183301) (lf 828750299346173984) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 15436177510))) (node (node (node (lf 4630618117) (lf 136349911154716) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 936836692550746144) (lf 31338833174565) (lf 31338833174565)) (lf 8634058124478159274122) (lf 16711884985)) (node (node (lf 1695879) (lf 1116991675177533484) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 7010429357724455305228) (lf 11879702695) (lf 11879702695)) (lf 8855378520966094717072) (lf 3244337)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 7674674278363839266836) (lf 136351858475188) (lf 136351858475188)) (lf 122610379350219) (lf 3506533)) (node (node (lf 10805829787) (lf 1144039664039788630) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 7674674287159932289060) (lf 125907571875973) (lf 125907571875973)) (lf 13282128667113555558440) (lf 136354072715354))) (node (node (node (lf 581639) (lf 1144026466007744540) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 891803994811842598) (lf 129204361732267) (lf 129204361732267)) (lf 112713566560397) (lf 3178765)) (node (node (lf 10805715081) (lf 112162266251316) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 7305604284502109274124) (lf 132503030833297) (lf 132503030833297)) (lf 121510330671253) (lf 3178821)) (node (node (lf 85232590957989897477251082) (lf 16644751446) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 7969741119849947774998) (lf 104466155389082) (lf 104466155389082)) (lf 1826911) (lf 3482023)) (node (node (lf 88521290514576) (lf 136355549855846) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007486189767) (lf 7969822193439333613606) (lf 127007486189767) (lf 127007486189767)) (lf 15906726061) (lf 139648445939736))) (node (node (node (lf 1155211) (lf 136351521865768) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 999900281473581112) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 5436465223) (lf 3162391)) (node (node (lf 29139004497941) (lf 1117010367412355124) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 7969759128750899150860) (lf 103916265447573) (lf 103916265447573)) (lf 119311441649815) (lf 3375437)) (node (node (lf 18143888236565) (lf 1080976074177347656) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 6789149501329412243482) (lf 140200551866527) (lf 140200551866527)) (lf 778273) (lf 102263909990424)) (node (node (lf 55528357437477) (lf 747678911131074580) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 828759095439196208) (lf 57730333745221) (lf 57730333745221)) (lf 140203907735783) (lf 139650190983192))))) (node (node (node (node (node (lf 155653) (lf 1966104) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 972858892500008980) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 7453367412465659838520) (lf 114912455614601) (lf 114912455614601)) (lf 140203773485263)) (node (node (lf 42334217707533) (lf 12482723880) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 104462732296254) (lf 95119232770189) (lf 95119232770189)) (lf 7449731147) (lf 3326231)) (node (node (lf 83418980732527781374738436) (lf 1144042960293019700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167217803412) (lf 7231952416195958210572) (lf 101167217803412) (lf 101167217803412)) (lf 999917878962077846) (lf 3211601)) (node (node (lf 1279038238836817932) (lf 1117009269242888264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019320927797406) (lf 6125057710773940551712) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7181475939) (lf 126453166161960))) (node (node (node (lf 1597575) (lf 139652338728984) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 720660611901685786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1071957873766760504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2089209)) (node (node (lf 647199) (lf 136354072313896) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 118756383457368) (lf 3288719403) (lf 3288719403)) (lf 5436448841) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 139654621216822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292327) (lf 7010483405318030360596) (lf 12819292327) (lf 12819292327)) (lf 136903762026697) (lf 3440987)) (node (node (lf 1302559) (lf 1144042961903632460) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 747687705076613156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13208364209916567371846) (lf 2080779))) (node (node (node (lf 10000343173) (lf 1080962877084827676) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 747687707224096804) (lf 31339370061861) (lf 31339370061861)) (lf 44535388872717) (lf 15839494332)) (node (node (lf 1187857) (lf 16644407340) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 7969660049559096819724) (lf 16040452267) (lf 16040452267)) (lf 6107603027) (lf 3473717)) (node (node (lf 48930482233367) (lf 128656551526476) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 7674755343157132083220) (lf 34638576050203) (lf 34638576050203)) (lf 122060556427418) (lf 3342697)) (node (node (lf 12819095707) (lf 1144039664308224090) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 8191237164420267802660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545429098538) (lf 136354878021734))) (node (node (node (lf 79174032212100) (lf 1144039660147474460) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167022243) (lf 91268592762918) (lf 129205167022243) (lf 129205167022243)) (lf 121510062301325) (lf 3162383)) (node (node (lf 14027202705) (lf 7822320306140008218676) (lf 14027202705) (lf 14027202705)) (node (lf 131953275027600) (lf 6789122472035066576908) (lf 131953275027600) (lf 131953275027600)) (lf 990910679573102740) (lf 3162439)) (node (node (lf 120409073885339) (lf 16107995236) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 7969849206241004863510) (lf 12685058205) (lf 12685058205)) (lf 140202699612319) (lf 3539315)) (node (node (lf 10805805200) (lf 675616919046504460) (lf 10805805200) (lf 10805805200)) (node (lf 8486466157489772093574) (lf 7969876236634862157862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906676909) (lf 117653515862040)))) (node (node (node (node (lf 286731) (lf 954873077803057176) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 738672811387944982) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 7969885253729721565240) (lf 119310502109321) (lf 119310502109321)) (lf 9372026984762097385646)) (node (node (lf 81000834017446539126980612) (lf 14630469672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 107761267179588) (lf 103915728511141) (lf 103915728511141)) (lf 14027448523) (lf 3195163)) (node (node (lf 99516339626117) (lf 16107618358) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 828739304229896204) (lf 34638441930791) (lf 34638441930791)) (lf 48934106603545) (lf 3375445)) (node (node (lf 121506572230805) (lf 1144034165542043720) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 6494001599448057430048) (lf 5033730115) (lf 5033730115)) (lf 1603338648727339044) (lf 1035922481624170540))) (node (node (node (lf 1335443) (lf 136355146186776) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 84671522996250) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 972891875701358672) (lf 129207314784459) (lf 129207314784459)) (lf 2089191)) (node (node (lf 1302673) (lf 136354877718568) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 5682263784414951669772) (lf 3154468903) (lf 3154468903)) (lf 132505178595529) (lf 3326247)) (node (node (lf 118208171532435) (lf 1117009268303364154) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 7969714097152671875092) (lf 1515577) (lf 1515577)) (lf 136354006221000) (lf 3244383)) (node (node (lf 6375612447) (lf 1117012568583127124) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 6789194542823244169252) (lf 125907840311491) (lf 125907840311491)) (lf 15503777959) (lf 136352864755784))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 972867688593031204) (lf 1400875) (lf 1400875)) (lf 1495239061920055308) (lf 140203773386943)) (node (node (lf 3288604689) (lf 1117018063456993324) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 5682272791614206427148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1531272257522516036) (lf 3359035)) (node (node (lf 48932092911641) (lf 125358553464916) (lf 48932092911641) (lf 48932092911641)) (node (lf 105016045559963) (lf 6789122477532624715798) (lf 105016045559963) (lf 105016045559963)) (lf 14832853205) (lf 3506539)) (node (node (lf 14966841503) (lf 1080990369707769956) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 6789194543922755797030) (lf 1630279) (lf 1630279)) (lf 130857723322538) (lf 819740897712504856))) (node (node (node (lf 109960827576454) (lf 1026915279751708712) (lf 109960827576454) (lf 109960827576454)) (node (lf 8633913990596238000266) (lf 828759097586679856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8117504253868195217548) (lf 3293455)) (node (node (lf 1812111379) (lf 7896161325630509187124) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 7674566187574735667212) (lf 3959873587) (lf 3959873587)) (lf 48934106488855) (lf 3293511)) (node (node (lf 120409073868947) (lf 16644882534) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 6272613645666841002010) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1144036915530023070) (lf 3219847)) (node (node (lf 2886000675) (lf 792710509358350348) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 6789194546121779052586) (lf 48933166964805) (lf 48933166964805)) (lf 13503516619794991923246) (lf 819749693805658136)))) (node (node (node (node (lf 548899) (lf 963882476215304216) (lf 548899) (lf 548899)) (node (lf 1026919682631049378) (lf 828744803935518742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 936859236700815496) (lf 7674755362948341383224) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057660081)) (node (node (lf 112711552966797) (lf 1026930672914726952) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 999907978054975558) (lf 130303739076749) (lf 130303739076749)) (lf 13893198023) (lf 3522845)) (node (node (lf 810733704834072708) (lf 1117004869988352054) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437260579666835947558) (lf 6789095454835348815892) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5973385289) (lf 3539285)) (node (node (lf 121506840682637) (lf 1144040762611908680) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 792721502327144480) (lf 13624729795) (lf 13624729795)) (lf 15369535652) (lf 900822189384204346))) (node (node (node (lf 1089541) (lf 10469310492) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 828750301493657632) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8634004080183119200394) (lf 1892535)) (node (node (lf 1433739) (lf 17047683112) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 6272559594774731063308) (lf 7449468967) (lf 7449468967)) (lf 132505178546321) (lf 3260715)) (node (node (lf 963857191810515078) (lf 1117021362931449914) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638497305) (lf 6789149498030877360148) (lf 31339638497305) (lf 31339638497305)) (lf 1558297154224275530) (lf 3375461)) (node (node (lf 4228112407) (lf 139654621462612) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 7231952429390097743908) (lf 112713432342661) (lf 112713432342661)) (lf 57731273269289) (lf 1026938372113596502))) (node (node (node (lf 13221798021) (lf 16644276252) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 828753600028540966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 114912724082829) (lf 3260675)) (node (node (lf 10805715085) (lf 1144042959756148780) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842879504) (lf 6789095450437302304780) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 121510599237829) (lf 3309887)) (node (node (lf 50031738724379) (lf 16644735060) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 7010501420816051503126) (lf 104466222637210) (lf 104466222637210)) (lf 14832803997) (lf 3285391)) (node (node (lf 2214830105) (lf 1144042963514245220) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 7305739406784581795878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177963) (lf 1035913683047514136))) (node (node (node (lf 221195) (lf 139649519812648) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 891813890416492600) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898083468) (lf 3227925)) (node (node (lf 10403111059) (lf 1080980470881746996) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 738667311682322444) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610110881991) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 2031856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 7305631313796454940698) (lf 105015911309471) (lf 105015911309471)) (lf 6376071201) (lf 85763786211335)) (node (node (lf 1351717) (lf 675621317093015572) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 7674674293757002055728) (lf 57730333745223) (lf 57730333745223)) (lf 140203907735787) (lf 139650056749080)))) (node (node (node (node (lf 1335429) (lf 131955623100440) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049348) (lf 972859992011636758) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 936849884542795832) (lf 1663051) (lf 1663051)) (lf 132507124760752)) (node (node (lf 7527046286980976582794) (lf 1026938369496236072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 111059802062922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040714439) (lf 3277089)) (node (node (lf 7822230220957683957892) (lf 1117018064128081974) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 7674539170375017906196) (lf 101717107859607) (lf 101717107859607)) (lf 12691760790363645214744) (lf 3490135)) (node (node (lf 8117414157133615939732) (lf 1117010369022967884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 972865487422292000) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616135) (lf 2031751))) (node (node (node (lf 2483200005) (lf 6715389547731715719196) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 972865489569775648) (lf 57727112241189) (lf 57727112241189)) (lf 1679437) (lf 16711876792)) (node (node (lf 1433759) (lf 1144013272941756460) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 7231790286609372577804) (lf 12819243183) (lf 12819243183)) (lf 1080978823360118928) (lf 3309873)) (node (node (lf 18143619768341) (lf 16107765832) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475188) (lf 7969822183543728963604) (lf 136351858475188) (lf 136351858475188)) (lf 122610379350171) (lf 3539301)) (node (node (lf 10805829783) (lf 1117019165787209814) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 8191183121224739258404) (lf 125908377247941) (lf 125908377247941)) (lf 13282128667113555558440) (lf 1035953267949748324))) (node (node (node (lf 1122439) (lf 1080980469271134236) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 909818393321357350) (lf 102815948431523) (lf 102815948431523)) (lf 121509793849485) (lf 3195149)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 7674539165976971395084) (lf 97318457409680) (lf 97318457409680)) (lf 120960776315076) (lf 3195205)) (node (node (lf 85232590957989897410068490) (lf 17047404630) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 7674674279463350894614) (lf 12685107381) (lf 12685107381)) (lf 6376087639) (lf 3359091)) (node (node (lf 88521290514576) (lf 139654621610086) (lf 88521290514576) (lf 88521290514576)) (node (lf 127008023060679) (lf 8191183122324250886182) (lf 127008023060679) (lf 127008023060679)) (lf 16175177957) (lf 98959536488472))) (node (node (node (lf 1269899) (lf 139650056749096) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 101164197412920) (lf 97318390292645) (lf 97318390292645)) (lf 6376005711) (lf 3211543)) (node (node (lf 46731190542357) (lf 1117018063993864244) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 765688909446594572) (lf 101716973625493) (lf 101716973625493)) (lf 14967038151) (lf 3457357)) (node (node (lf 18143888236557) (lf 1117004871196311624) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 7674674281662374150170) (lf 860289795624386718) (lf 860289795624386718)) (lf 729169) (lf 109960491499544)) (node (node (lf 55528894308389) (lf 792714907404861460) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333810761) (lf 7231979461982978293816) (lf 57730333810761) (lf 57730333810761)) (lf 132507192058063) (lf 1035930175722176536))))) (node (node (node (node (node (lf 548869) (lf 2031640) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 999880490264281108) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125705) (lf 7674728341350577111096) (lf 119310502125705) (lf 119310502125705)) (lf 140203773485231)) (node (node (lf 42334217805837) (lf 136351924568104) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 891820487486259268) (lf 130303739125925) (lf 130303739125925)) (lf 6375989319) (lf 3408153)) (node (node (lf 99516339626131) (lf 136355549446196) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366241058964) (lf 7453313345080875483148) (lf 103366241058964) (lf 103366241058964)) (lf 1777753) (lf 3244369)) (node (node (lf 88521223397517) (lf 1144030867007111240) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371806279240076607646) (lf 6493992592248802672672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7181492323) (lf 16106455047))) (node (node (node (lf 1204363) (lf 139652607197208) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 747682209665957914) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 7969930296323065118788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040039)) (node (node (lf 647215) (lf 1035953265466703912) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1071975467697684568) (lf 3288719399) (lf 3288719399)) (lf 12396576851988690042896) (lf 3227943)) (node (node (lf 84023517546404981246148614) (lf 16644522042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292311) (lf 7231844334202947633172) (lf 12819292311) (lf 12819292311)) (lf 1117012018962530504) (lf 3473755)) (node (node (lf 2214846491) (lf 136355549642828) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 6789167521225479897124) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911047) (lf 954873077803057159))) (node (node (node (lf 11074084997) (lf 1116991674103791644) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 792723703497883684) (lf 57727649128485) (lf 57727649128485)) (lf 1495239061920104516) (lf 17114718431)) (node (node (lf 2214731789) (lf 17047060524) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8191020978444014092300) (lf 12819226791) (lf 12819226791)) (lf 6107619411) (lf 3506485)) (node (node (lf 48932092846103) (lf 16644669516) (lf 48932092846103) (lf 48932092846103)) (node (lf 1414164371814629402) (lf 8191327227616722354196) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 999920078253801626) (lf 3359083)) (node (node (lf 14966579355) (lf 1117019166055645274) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 8191264186018032074788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630361895557480490) (lf 139653412905062))) (node (node (node (lf 900799099506311300) (lf 1117021360918183964) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1071947979906990118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130306155323533) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 1144024268595068980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275011216) (lf 7010483400919983849484) (lf 131953275011216) (lf 131953275011216)) (lf 1761367) (lf 3211591)) (node (node (lf 102815008776339) (lf 16644866148) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 8191327228716233981974) (lf 12684992669) (lf 12684992669)) (lf 1144036915530088654) (lf 3252619)) (node (node (lf 1335331) (lf 693631317556019212) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 7969885243834116915238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906480301) (lf 125351036780568)))) (node (node (node (node (lf 548875) (lf 136352864206872) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 747680010642702358) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 8191246182614638837816) (lf 119311039013001) (lf 119311039013001)) (lf 9372022478413690945710)) (node (node (lf 81000834017453136196747268) (lf 1966120) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 909835985507401798) (lf 97318390243469) (lf 97318390243469)) (lf 14027448519) (lf 3244315)) (node (node (lf 117108525670533) (lf 16644489270) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930775) (lf 5682272796012252938260) (lf 34638441930775) (lf 34638441930775)) (lf 5973401673) (lf 3424597)) (node (node (lf 103914386186381) (lf 1117018065336041544) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 6789149504627947126816) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 136351522545716))) (node (node (node (lf 1597587) (lf 16644964376) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 738678308946083872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 999917871512141912) (lf 129207314800843) (lf 129207314800843)) (lf 2089175)) (node (node (lf 1433745) (lf 139653412601896) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 5903624713299868942348) (lf 4228243499) (lf 4228243499)) (lf 132505178579145) (lf 3162411)) (node (node (lf 118209782145171) (lf 1117010367815008314) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 7674584206371291693076) (lf 31339772813353) (lf 31339772813353)) (lf 136354006204616) (lf 3277151)) (node (node (lf 2080595991) (lf 1117018066141347924) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 7969786163542802956324) (lf 125908377182403) (lf 125908377182403)) (lf 130857387475110) (lf 1035940073810214988))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 90169081135140) (lf 58826892337187) (lf 58826892337187)) (lf 114912724082885) (lf 140203706269886)) (node (node (lf 5436088337) (lf 1144039661221216300) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 5903633720499123699724) (lf 1450033) (lf 1450033)) (lf 1531272257522515988) (lf 3506491)) (node (node (lf 84628054252200188107210772) (lf 126458065109076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399583387) (lf 720658410730946582) (lf 103916399583387) (lf 103916399583387)) (lf 14832853197) (lf 3162479)) (node (node (lf 8191210140627843104918) (lf 1117019166726733924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 792724800862027814) (lf 56630687899719) (lf 56630687899719)) (lf 1071986469458493610) (lf 10469212184))) (node (node (node (lf 109960827576452) (lf 1035922479140667432) (lf 109960827576452) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 972874285662797872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8707800064226900869260) (lf 3326223)) (node (node (lf 1812127763) (lf 8412670159695316156468) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 7969714092754625363980) (lf 1482805) (lf 1482805)) (lf 52232641372183) (lf 3342663)) (node (node (lf 6862900449933387776138) (lf 17047535718) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1432179319744348190) (lf 6789122479731647971354) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1144036915261587614) (lf 3416479)) (node (node (lf 11208532131) (lf 891789701160681484) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 7969786166841337839658) (lf 57729259987013) (lf 57729259987013)) (lf 1648378493358686254) (lf 12080021528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353132675096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 891795198718820374) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 7969903268128231079992) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507124990160)) (node (node (lf 6346382602072256233604) (lf 136352864206888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 108860778807366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14966972619) (lf 3178785)) (node (node (lf 954848892909928580) (lf 1117009268034928694) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437233557518980268054) (lf 7010456383720266088468) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5973385241) (lf 3359063)) (node (node (lf 103914386137229) (lf 139654084493384) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 7674674284960909033504) (lf 1613893) (lf 1613893)) (lf 129757741613220) (lf 14228185172))) (node (node (node (lf 1409392645) (lf 900805692213231644) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 882793497022201888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8634058124478226456714) (lf 1761463)) (node (node (lf 1695883) (lf 98967589650476) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 6493920523659648335884) (lf 7449600047) (lf 7449600047)) (lf 1080978823360118984) (lf 3375405)) (node (node (lf 963870385950048390) (lf 136355549495354) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297269) (lf 7969741118750436147220) (lf 136901614297269) (lf 136901614297269)) (lf 1558297154224275482) (lf 3424613)) (node (node (lf 6375596055) (lf 1117012568717344854) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 7305739405685070168100) (lf 125908377215173) (lf 125908377215173)) (lf 57731139051561) (lf 1035945571368353878))) (node (node (node (lf 188423) (lf 17046929436) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 855775197792813094) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 121509793849541) (lf 3293443)) (node (node (lf 11879456909) (lf 136355549380652) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842846736) (lf 7010456379322219577356) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 121510599237781) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 17047388244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 8191093041535610290198) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832738461) (lf 3309935)) (node (node (lf 2214830097) (lf 136355549839460) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848774) (lf 7453313359374526644262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726117) (lf 131951864545304))) (node (node (node (lf 352267) (lf 12080021544) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 936849886690279480) (lf 24741897609229) (lf 24741897609229)) (lf 1695823) (lf 3277077)) (node (node (lf 84672462880915) (lf 1117009267900710964) (lf 84672462880915) (lf 84672462880915)) (node (lf 1387139475112755220) (lf 6789149493632830849036) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 122610110881943) (lf 3260747)) (node (node (lf 8043618172539877081226) (lf 2081008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866551) (lf 7674566195271317061658) (lf 140200551866551) (lf 140200551866551)) (lf 778321) (lf 85771235328024)) (node (node (lf 29140078338083) (lf 693635715602530324) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 7969822198936891752496) (lf 48933703852101) (lf 48933703852101)) (lf 132507192090831) (lf 12214255640)))) (node (node (node (node (lf 1597573) (lf 136353669611544) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 999881589775908886) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 972878681561825336) (lf 58829979623499) (lf 58829979623499)) (lf 132506990543024)) (node (node (lf 7527046286980775231620) (lf 136353803845672) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 972891877848842320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16040845519) (lf 3195173)) (node (node (lf 954862087519248516) (lf 1144039661892304950) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639143) (lf 7969687075554907602964) (lf 12416639143) (lf 12416639143)) (lf 119311441764553) (lf 3277145)) (node (node (lf 8117414157133615939724) (lf 1144034165810479180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 6494001601647080685604) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616103) (lf 2031627))) (node (node (node (lf 4630683653) (lf 8486276978811053899804) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 999887087334047776) (lf 31339370061863) (lf 31339370061863)) (lf 44535388921925) (lf 1941725)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 7305577262904345001996) (lf 16040468655) (lf 16040468655)) (lf 1080978823360086160) (lf 3375413)) (node (node (lf 31337759301653) (lf 16644636744) (lf 31337759301653) (lf 31337759301653)) (node (lf 16644513974) (lf 828743702276407316) (lf 16644513974) (lf 16644513974)) (lf 121510733373595) (lf 3359079)) (node (node (lf 12819112095) (lf 1117021364810498134) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 828752498369429540) (lf 125907840311429) (lf 125907840311429)) (lf 1925227) (lf 136354743804004))) (node (node (node (lf 1237127) (lf 1117009266290098204) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 936839991085629478) (lf 129205167038635) (lf 129205167038635)) (lf 130305886871693) (lf 3244301)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (node (lf 131953275027628) (lf 7969687071156861091852) (lf 131953275027628) (lf 131953275027628)) (lf 120960776315028) (lf 3227973)) (node (node (lf 120407194837147) (lf 16644784218) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 7969822184643240591382) (lf 12685107373) (lf 12685107373)) (lf 12913148743045081579550) (lf 3391859)) (node (node (lf 10805821596) (lf 136355549888618) (lf 10805821596) (lf 10805821596)) (node (lf 7896134315035445444742) (lf 828753597881057318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177933) (lf 327704))) (node (node (node (lf 1400971) (lf 12214255656) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 1071957875511640120) (lf 103915728511147) (lf 103915728511147)) (lf 7449747535) (lf 3227927)) (node (node (lf 46732801155093) (lf 1144039661758087220) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 6789194529629104635916) (lf 103915996881045) (lf 103915996881045)) (lf 122609976533143) (lf 3490125)) (node (node (lf 15944730714125) (lf 7896161336625625464904) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298414) (lf 7969822186842263846938) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 5973352481) (lf 126453166161944)) (node (node (lf 55528894341157) (lf 828743704423890964) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 7305766438277950718008) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735759) (lf 14227767320))))) (node (node (node (node (node (lf 155655) (lf 2080792) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 81372988112916) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311039013061) (lf 882806689014251576) (lf 119311039013061) (lf 119311039013061)) (lf 8855513644349823500462)) (node (node (lf 80999653353768227677749252) (lf 13422362664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 936856483760046148) (lf 103915460059277) (lf 103915460059277)) (lf 7449731143) (lf 3522841)) (node (node (lf 117108525670547) (lf 1116994974383554614) (lf 117108525670547) (lf 117108525670547)) (node (lf 846777897163456660) (lf 7674674273965792755724) (lf 846777897163456660) (lf 846777897163456660)) (lf 5973401685) (lf 3293521)) (node (node (lf 103914654638235) (lf 1117010368754532424) (lf 103914654638235) (lf 103914654638235)) (node (lf 1597507) (lf 6789140497428692369440) (lf 1597507) (lf 1597507)) (lf 57731139018789) (lf 16106455051))) (node (node (node (lf 1335435) (lf 136354743484440) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 891797397742075930) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 936856481612562500) (lf 120410416455883) (lf 120410416455883)) (lf 2040023)) (node (node (lf 81605370723245044590002182) (lf 136354743484456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 122054918340702) (lf 4228259887) (lf 4228259887)) (lf 114912858317001) (lf 3260711)) (node (node (lf 84023517546408279848181766) (lf 17047175226) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282290327) (lf 7305631310497920057364) (lf 12282290327) (lf 12282290327)) (lf 119311374647496) (lf 3490139)) (node (node (lf 2214846487) (lf 1117010369559838804) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 7969759141945038684196) (lf 117111478853827) (lf 117111478853827)) (lf 16040911015) (lf 963880280748900424))) (node (node (node (lf 13221568645) (lf 1144013271868014620) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 828752500516913188) (lf 57728185999397) (lf 57728185999397)) (lf 1495239061920104460) (lf 17114718399)) (node (node (lf 3288473613) (lf 1144024268058198060) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 666609717644263436) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 3522869)) (node (node (lf 31338296188949) (lf 17047322700) (lf 31338296188949) (lf 31338296188949)) (node (lf 1414162721943142426) (lf 5903651740395191353366) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 120960977551514) (lf 3441003)) (node (node (lf 12819095703) (lf 1144040763819868250) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 972867686445547556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411765419) (lf 17047683211))) (node (node (node (lf 900799099506311300) (lf 1144042958682406940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 891806193835098154) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130305886822541) (lf 3244303)) (node (node (lf 1204243) (lf 1117004869854134324) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 7231844329804901122060) (lf 3691421747) (lf 3691421747)) (lf 52232775721031) (lf 3227975)) (node (node (lf 120407194820755) (lf 17047519332) (lf 120407194820755) (lf 120407194820755)) (node (lf 851282596235411612) (lf 972859989864153110) (lf 851282596235411612) (lf 851282596235411612)) (lf 1004422578034032798) (lf 3449251)) (node (node (lf 2617548835) (lf 720652915320291340) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 891803992664358950) (lf 1646665) (lf 1646665)) (lf 8855504637150434525356) (lf 16643325976)))) (node (node (node (node (lf 286739) (lf 139651399090200) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 765694409152217110) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882211819716) (lf 891813888269008952) (lf 972891882211819716) (lf 972891882211819716)) (lf 132507192107185)) (node (node (lf 112710479126669) (lf 2031656) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 936857583271673926) (lf 130304007577741) (lf 130304007577741)) (lf 14966989007) (lf 3277083)) (node (node (lf 117110136348821) (lf 17047142454) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 6125012668180596998164) (lf 31339772698647) (lf 31339772698647)) (lf 5973401625) (lf 3473749)) (node (node (lf 121506572230797) (lf 1144039663100264520) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 747685506053357600) (lf 13356277955) (lf 13356277955)) (lf 15839568068) (lf 900819990360948790))) (node (node (node (lf 1597603) (lf 774704900767809564) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 747685508200841248) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 129207314768067) (lf 2089143)) (node (node (lf 1695889) (lf 136355146186792) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 6051198665889813790732) (lf 7449468971) (lf 7449468971)) (lf 114912724066449) (lf 3195179)) (node (node (lf 118209782210711) (lf 1117018064396517434) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 7969732111551181389844) (lf 31339772813337) (lf 31339772813337)) (lf 1794139) (lf 3318163)) (node (node (lf 4228112411) (lf 1117019165652992084) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 792723701350400036) (lf 117111747322053) (lf 117111747322053)) (lf 57731273498697) (lf 136353133191244))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 765703205245239334) (lf 58827831877675) (lf 58827831877675)) (lf 121510062301387) (lf 3195139)) (node (node (lf 5436219409) (lf 1144040760732860460) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 6125012663782550487052) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1531270608053633044) (lf 3244351)) (node (node (lf 10330573028832560988180) (lf 128657088397396) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 6125057705276382412822) (lf 105015911211163) (lf 105015911211163)) (lf 14832853149) (lf 3244399)) (node (node (lf 1318945) (lf 1144040764490956900) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7010591501604692099110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129758144315562) (lf 900805692213133336))) (node (node (node (lf 1138699) (lf 131952938418216) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 96766150901808) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 3178773)) (node (node (lf 10134659219) (lf 8486457135990288580660) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 6789140486433576091660) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 12617996333166656897094) (lf 3162443)) (node (node (lf 8043492070650799079562) (lf 16644915306) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 7010483408616565243930) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 11476967587) (lf 972854494453497868) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 792726999885283370) (lf 48933703852103) (lf 48933703852103)) (lf 13503516619794991923246) (lf 131953475354648)))) (node (node (node (node (lf 1138821) (lf 963886874261880856) (lf 1138821) (lf 1138821)) (node (lf 1026919682161262724) (lf 909809597228335126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 972891882211819656) (lf 7969930289725995352120) (lf 972891882211819656) (lf 972891882211819656)) (lf 132507124990128)) (node (node (lf 7526974222789667537028) (lf 136353132675112) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1071965572093034566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040714443) (lf 3211553)) (node (node (lf 954862087519248530) (lf 1117010367546572854) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 7231817312605183361044) (lf 105015777091751) (lf 105015777091751)) (lf 48933972287513) (lf 3408215)) (node (node (lf 6936696433977169445004) (lf 139654621364296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 7969822190140798730272) (lf 46734412161093) (lf 46734412161093)) (lf 129757741613220) (lf 15435874315))) (node (node (node (lf 2483134469) (lf 954848888546983964) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 891800696276959264) (lf 26940786663461) (lf 26940786663461)) (lf 8634058123378647646346) (lf 1144050660230742198)) (node (node (lf 1302663) (lf 7822230229749414133804) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 6789068428839538032652) (lf 11879702699) (lf 11879702699)) (lf 941365585509941392) (lf 3178801)) (node (node (lf 963870386419851398) (lf 116561655005256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416630964) (lf 7969786154746709934100) (lf 12416630964) (lf 12416630964)) (lf 1558295504352788506) (lf 3457381)) (node (node (lf 6375858207) (lf 1117018066275565654) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 7453313358275015016484) (lf 117111478853765) (lf 117111478853765)) (lf 1621353597059760200) (lf 139652338728971))) (node (node (node (lf 319495) (lf 1080976071224557596) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 882796795557085222) (lf 102816082665643) (lf 102816082665643)) (lf 130305886871749) (lf 3318163)) (node (node (lf 14026940557) (lf 1116992775226048564) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 7231817308207136849932) (lf 132503030849709) (lf 132503030849709)) (lf 119311307415701) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 16107880534) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366643761306) (lf 6789149499130388987926) (lf 103366643761306) (lf 103366643761306)) (lf 995415378645057692) (lf 3342703)) (node (node (lf 10625473221738958618640) (lf 1117021365884239974) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821735768159698950) (lf 7674674288259443916838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726093) (lf 136349911056408))) (node (node (node (lf 614411) (lf 954862082686615592) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 972878683709308984) (lf 26941055082509) (lf 26941055082509)) (lf 5436465227) (lf 3326229)) (node (node (lf 1220629) (lf 1144030865664933940) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 6789167508031340363788) (lf 103916265447589) (lf 103916265447589)) (lf 14564384967) (lf 3342667)) (node (node (lf 1286173) (lf 2081016) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 7969714100451206758426) (lf 140200551866543) (lf 140200551866543)) (lf 6376005665) (lf 100064886702104)) (node (node (lf 29140078370853) (lf 720657313366802452) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 8191183127821809025072) (lf 57729796874309) (lf 57729796874309)) (lf 132507192090799) (lf 918834384642424856)))) (node (node (node (node (lf 1204359) (lf 139652204494872) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 82472499740694) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 8781623057767711047736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987)) (node (node (lf 253969) (lf 1035947767908483112) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 114358336946256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1712209) (lf 3227941)) (node (node (lf 47832447000599) (lf 1117021362663014454) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639127) (lf 6272613642368306118676) (lf 12416639127) (lf 12416639127)) (lf 136903762043093) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 1117018065604477004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 6789149506826970382372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273252903) (lf 2031755))) (node (node (node (lf 4630814725) (lf 1144008873821437980) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 87970057879584) (lf 57727649128487) (lf 57727649128487)) (lf 44535388921869) (lf 1941693)) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 7453151215494289850380) (lf 11745452199) (lf 11745452199)) (lf 1080978823225868432) (lf 3391797)) (node (node (lf 48929945346069) (lf 17047289928) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644513972) (lf 7969849205141493235732) (lf 16644513972) (lf 16644513972)) (lf 122610245001371) (lf 3424615)) (node (node (lf 14966595743) (lf 136355549724758) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 8781478931584518651940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076604459) (lf 1053968765970890854))) (node (node (node (lf 1368199) (lf 1144030864054321180) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 972868788104658982) (lf 102816082649251) (lf 102816082649251)) (lf 121510062301381) (lf 3260685)) (node (node (lf 11879587985) (lf 16644472884) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 6051252709085342334988) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 118761551593620) (lf 3260741)) (node (node (lf 102814874558611) (lf 17047437402) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 8191183113528157863958) (lf 12685107357) (lf 12685107357)) (lf 140202699612375) (lf 3424627)) (node (node (lf 88521290514576) (lf 17047683312) (lf 88521290514576) (lf 88521290514576)) (node (lf 8486430125394151096454) (lf 8781478932684030279718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177901) (lf 109955994943512))) (node (node (node (lf 1663115) (lf 963870381587218472) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 891817188951375934) (lf 97318390292621) (lf 97318390292621)) (lf 5302214727) (lf 3277079)) (node (node (lf 46732801187861) (lf 1144040761269731380) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 7969786150348663422988) (lf 103366442524836) (lf 103366442524836)) (lf 14967038103) (lf 3539277)) (node (node (lf 18143888187405) (lf 8412670170690432434248) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196298398) (lf 8191183115727181119514) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 663585) (lf 900805696709787676)) (node (node (lf 88253503491431971867082756) (lf 891794099207192596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 7674701319752812838968) (lf 119310502125765) (lf 119310502125765)) (lf 140203907735727) (lf 15301640216))))))
set_option maxRecDepth 524288 in
private def p24083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d2118c05f046108be02f822e8467017c119426d80fa09b2132c07d04c9099e03e826684d301f4134426b80fa09aa1efc06107bd04c602e8130826f017409b413980ba04e2035c05b00d5025e03c8096812b01e404a409b80f2026a09ac05d026904ce02e813280cf016c033416f80f605ba0b6c07b02d905ce03d817287c301841f043e380c20f8a1eec06107b931ae1c98c6a989701146254c53808e314a618c05f18610a4614886429aab0b2467d4cab80ba32aa660c05d1981354e03980eb02f205526a8c5d70c85353e2e9861c833301740dd8130832f066432081968d1f01d40d783430d1e055269bc05d037634da655c04119550f9603083e48d9f19f4367468f8d1e095265bc5470ad51ace2f9864c8d1f1acc34746d38e5e1b4a352c2b100ae06bc1a18cb706de1a943b286ce8def1b5437b46a9895a11a2344c7690d11195600a86550d51353607880309a97017c0dd831b026135260dd80c08d5f1abc12a4c3580fa30d26a3c2c30c19351602d804500cd350e06c81e09a8306fc0f0466983760782053c669014d330e020805b198534fe0228c569a7b01146404d3b81c612340604d3981c6018e24780c08043008400d80629a6f04c400c8caa80db011c03646758ea619d269ac07519e134ce1c6876c99ab33540534d31855632da697c0e31a5534b637286f18ed61bc2695c07d056e030221ac07f08690b6616c80c09a5302bc0f04cd7814e335c091443980fe10e2693c05f05720302691c1af00e6348a692c0af017e0b6a691c0ed1a430c4467847018e02129268fc4b1018119b633680a69a3b02ac05d82da8edb16fc21246638cc6029a10dc21b04451d763b6875d0c41335666a82248da31d4c3684d1b8cfa1a3268cc2bd0c19345e02e81c909ea04ca36ec7650db934560f7829a8ddb1b543764d1383de0842332c665014d332e1a180a719960552688c2bd0c29343e1d48c3c99a707b4669425186860942686c4c50ab614d2658c05f1961342e03a82508d671d4c3594d0980b6010c6554cff80b633fa683c7090daa1982675c07901aa0a346754d0581be078232ac72f0ca9340e15c822c816f02ac05b8cdc99630ae465847218eda1c82358c67d0d6119ae33580a69a030ba4178434585d20d1267fc0db19b933f617482ee99f712440604cf9893a15aa672c0d119c932ee02e81c7197533de17d8210999303640ec46af814e332435746ad8ed21ab267ac7650d4933ce0bc81d699e301540538cd7025133be07081e08cb71dac32d4ced8b1632fe3108cbf0e6533ae025809499d31dac3574cd599aa1a92670c05719c1339e0d2817b014e022433187690cb1339603c80410129199e33380a68dcf1d943734ce38d521cbc3754ce183d6088a66fc38d09da0f5a35dc6bb014d3376021806299b701fc24580c099b3335c05341218242029a33ec7650cf9335e33e8cd58eca199a090c66918ea048235dc66b05a6195e32b86ba8cf31da433c4cd3858a017c18b822c99a31d4c3474ccf83860e02345c76b0d1532be0558cae8dc71da43714ccd814e332e3458cc98ed61992663c68f0ea61bd20b8c07b02e1331605582da998703440314cc181de04c233fc67f0ea61a9a338c76b0ce132fe3b7875a98d301fc6344cbd8cae1aa265dc3190261086e35480a70cae19aa109c2130036086a65cc40b00d105d603d8174996f07ac110417581e605d2167c2cf196b029c35b87690cc532ce02f82c5196307b4116406980b601a2657c0ad070132b600e802f0421310e0238c4299570364031437f80f605d21bec37f01760df2654c3af1943154426d46cb99421b2a047c08f08e506060a981808d7f1db435f44ef879a13ba653c04b0429329628f8ca3821e1372650c76f0d79327e26184cc8ebf1534321431385ce087c18947278ebe1882386c7670e191b3639387310d993276385871f8ede1c7a64dc0df05b5326629a8c978c421c8c3b3875e8e2b1dbc38a46c18ece1b0264ac50f023e13c2649c2c104c9324615f8266897f175c2a6842b08d112d625a80af097d323e2c7863d09b5323626084ca9917006401683c0991307bc1ab4c8786a60d5c03e81ef0582099a642c1ef05020992641c4fd01e9320602d80db00c531261c98c4898ff01fc249839308711a863508a9d07e22a42350cc79153e0fcc54742d185a21a843b486b698fb0d741ab4c7b815e02f40ed4c7987f60fbc54a406580c20f7c31883dc800b016c06c806480030014001800108f20fbc27583cf024631de3748c758ea619fa639c35b05fd31c60df8c5b0c5a15aa637c0b5017200c2636c6310a06018424983de98d7018424983dc98d3125421c4c678c46189c2b24c6580c2189431383e498c723541ae893498c3016c070840d00c9317e30a861d057a317624e80c098b706fc2b34c5981b206ec0ed4c5781b2315602d806298a70364628c05b08160192627c2fb0239078e077811483bb078c05581dc924f23141ae8926989b230c1ae89249897016c06d8066989301fc2498430988f06fc0ed4c4180fe0e446204569891a01841fe838f07bd15962b480bd0ac9311602d848d08060f7a621c05b01ba10240324c41889a122c2184c3f891a100c1ee4c3d841e081c0184c3b8aaa30e61b28642986f15543214c35858609a2619c41d0a6d30c60f882bf046930be2ad84c50a65) (q (ReplayFast.packedGroup 6 0x1f4559817915c114ce20e8532964701fc03d854b0a8d2c36260850b0999171620e85c4959f1b1c3894acb959e0c445868b4702fe2b2a587c0b11b512b3e03c807b16d22c3c0bf8ace962b1cdc2c44b1183f2387a568c07900fa01ec5688b6b02fe2c42572c07f00fa366256ac07900f62b547358b2302fa2b9256acad516dd2b6e0bf817915b52b5658a817f15a939ae0bc817b15712bb60be8aec9cd30afc0f8822e9ccf161c4494e658572397a731c04d0131398603a82a30cd5397e0f6822e9cbb383c1b280969cb715b405584ba9a5b11fc1c683d71a5a109272cc0e30975395e241838d0b420f5a72ac5a107a9394e0768cd69ca310cc21c8e4f8a9a150a726c0d504fe0262725c1c3069e05b2724c0df037a0302723c0df037e0302722c49b07c5390e15b827b1c8307bc1324e3f94de092411e8a629c7b160c2c64e3b887e10f455d4e3981c2034c5604e378a62107a6aec03d1ab938d603e82c1018138ce07480ed1555335e02a8cd69a3706b40aa8d1b024538c6243859b07a138be05f80af045e006c0334e2d838203cc09c4e2b89e638a624c83e29c2b124c70a4cd9834e33640934e2786c60c02712c1c3069e388e160837a9c430d3c64942e581aa026216ec2e5015a0b725accbd9061a2d6270fc5810b153876260850709991cf639e873299db1604676411d81e205b208bc11d0032045a70dc2c1070538661618c849c2f174c3214e1587260f7a709c7310e8d38462ed861c9bff08142c843c99bfe11221dfc3bf003a0f22707c0d7013138361c883c09c17152c26e4e0984160c12703c3bb09c11ad63a286b49c0b0eec2ca46cb8d963402701c54d08561502700c54f1bf937fe3a286f89bfb058c2a14c8f876a323a6fdc6db0e050b6616b82d89bf30d743214df78bfe03026fac10f0609060e07f818286970d2c3214df384ba172a6f8c25d06a137be0f782669bdb19241a94deb8b0617126f4c4c30a6d379e02b86eb0dce32f4333800b0445379603b84830cc5378e03c80d30181378600c82109bbf18fc32084689bbb15342a34ddb871e0ffc1ee4dd9809a025a6ebc2fb009e085a6eac65b0dc9374e0df80e100c51d5e02a84ed0eae31dc094408782fe021a6e8c2a706d5373e02080969b9b0af430884910c0d372e0e080f302d937262cd85ea9b8f07040984dc584260d8c18082129b870e3c27e8d6e9b83032401c8443011536fe2ea85ce9b7b10340354dbb89d204a26dcc611097936de31f86149b6b02ec0f04db38aa6190a665c075055a332a6d8c36305fd1abe03a82ad06861aba14cc48d07bd0a3e14782989b5f0104625828d013212b41724dad85760b6a6d5c49907c936a601281309b4f00ac0894da5839204c26d1c5d70b9d368665d8d9f803231526cec01718a9366e2e98d998be617326cbc38106be0d5a6cac2bd05b5352602e8d488c27184c3214d93837a34126c8c0bf096d363e297815a9b1b0d0c0d781549b170d942ef829c9b130aec0e58d389b0f072c62e4d858a3a32a26c1c389079d36062fa80c09aff13940994d7d8bba190a6aac1c700ba35526bdc133005a0f726bcc2a50b3a17aa62ec2c918b935de24c84fd07c535d6339865c9ae7174c2e74d71881212da6b7c49907b935b622180889ad7154426e4d69891a0f7200ac12318ea00526b3c48d096d35961c783c09ac700bc1e14d61854a167416882228e87088c2ddc6ab0e8616ea6afc4ed02511c0633187009abb13240814d5b8246346c0ab4d59871e0f926abc5510c8534ee24d838f07bd34ce2cf8d2387120f4267bc48d07c90a662328098852b0a6431f829499cf12b430e4ce38c960b241c1471b8e361d6a66fc0d708c20262149c5d9053506460c881930c850a46149829099bb010c62a4cd58c6a04ca627c0e1096d1dbe0228c548edb338c1e8421b80ae086a3b5c05719a91da60628ce68d1f0ab4347425180ea09423b3c2a705a91d9603b876c8ec701dc6994761891215723acc2b11a451d5e2408cde8eab018469d4753809e33da3a6c04f189d055603981548443015c110408b80e2022a046c0710119094e03a825282af01cc0ab415b80e6056a1e9c05907a50f4602c83d0810f01c4043442180ee10821e7c059079d0f5e02c83d687ab01641ea415980e60562113c057044d088e02b8222844b015c112412980aa04a2091c0550245049602a8124824f0154093441f80ee107a211c07708450226038808884ab01d412a442580ee109239fc05d19b91c9e3b387268e6b1d9c39f47198ece1c62398c7670e6919463b286508d3f1d9434f46738eca19ca331c7690cc51bbe3b4874c8daf1da437746c78dae1b1a349c6d70d251a1e36b86868e371cc438d47118e621c4237ec7310df91d263ac87488df71d6437d47378eb21cda329c76f0ca51d163b787448e7b1dbc39e46d58daa1d5a3a1c6d50e851c2636a87088dc31b54370472f8e5e1d523a0c72f0e811cb63a9872c8e3b1d4c38e469b8ea61a6a327c76b0c9d1b6e3b586da8d3b1dac34e46218ec618823adc7610c41194e3ad8620802b194c00a46518ca20052327c64f002934c602b8d309aa706946a94d0380be340a652c5531949324603e8c90992701f46494c8580fa321261fc061187d10c603f8430813b01e404e409980f20262116c05f045910ce03f8432886f01fc21b423580be) (ReplayFast.packedGroup 6 0x277e02a8cd88fff074c3ff42879daa13420e8c1d103b7254c311895483a33d447af8f571eb20a1c7aa807f084e3d4c6e5854d085209bc4ef80650c8609f414081db1ec22cbc6368b350a4a07444294b358c5a25da597c6230c4e3d8c49c885503a303fc5958b35168a2cfc59b8b2f168207540e88057056208dc24282ce9ec7189c29349398a26141c49c4f6191be188c4704c6d8a0a31b43044f5d8586185a4efc07f084e3d5c7a984ad1eb63d744ef4f5f83e20afc1364f5d8c9a18ac3034f5b8c4625d27acc01b003209b405d816c9eaf02b4055826d005605b2143c54d050e190c14085909eab03c408d46098a26141c4c34287850e1534239864304fa109c03f8f5308520f147aa8ce70c113d56326862b19ce181a7a8c54d1bf10a1e2a682870c8518263048f509ea70b0472581c3003e03027a8c6190c9a25d2304c2c30c11076e0dc81da999706bc66546af835e1aba6d7c0d51b5d3d3e06c806a9d2f0e2c74b4e77873239da7a6c0cf05a9396e2478e5a8eaf06d43ab4dc9890e37226b0c23f1ac1317603c8c5c811700dc0454f4b85723aa270cc63f1c313a360d88e8c9b7706d46dd4e55890e39526b6c0c91ad9392615d8e489a3703b468d4087806a021a673c5dd19cd094615682508ecf032c3b3476388fe1d8a3b0c1b70ec13d262a58dfc9e1711dc7854f05838a3c127a3c1c51ddd3b7e01a8ede9ca7155472942598bb209627a2c1bb02653a860798ea099c7072c6714e5d81ae39726e3c0f31b8d3d0e2ed8590851f035c1474f418baa1722776c2c11dd939be1b08e6e9e733ccc79c80989e7f013c2704f3d8722138279dc435086600bc6fe826a9e73006c00e8267017e10ca79bc63d1bf93cd679a8099013a02bc6fe84349e6b01242704f33815a02bc133802f08653cc624e82c301813cbe13382c106a5376e24c84f31bb53cb60f6822c9e570d6c1a84b118b622c42794c2b904653c9e0158019042d3c960f682309e4717542c84f2186b60d4a78fc38907a5026e06b809a8c0f125c16185c70c0d3c760f3823904413c6e24e81cb0c9615aa744c1eb1d113c662af854296ef013c08d4aed873a38f256ecadd15da2dda63cca9f18f22a8a4c9c9930732268262ec05b01a2317278bc0a50146088478ac67f024d3c4e2068e869e23079c15882209b9f03446e74f0f83de0852786c38f1ad13c2e1c5843d083d32460f88c909e130ac4185876a9e0f00fc1fb858707413c1624a853f0ad532ee0798cba9e070b6c2ef82e29e0316b4193863102713bfe28389529dfb013404a4efb80d601a40578ef9803a0f7274dc5a11d351a7e2aa81a08403197434f82009def061404b4ef58986132a765c1e71d953bce29785669de317c42d64eef8a7e05ba776c34919093bae108859495bb05fc0bc8adc9dd3113425b4ee7836a3b9627681229dc711346208ee19c160f0276fc17f018a022276ec55309b93b6e08186730d192ba601a80c515d13b662a884e09daf3b1476b8a849d8b3b1454583e9153d3b5e54783f715293b161f88ec4811709dc0454ed58e261b1c17a4ed387e60fe45424ed183d6086a670c2ab19c13b3e54a83eb15153b3600883d69d933b245484ecb846e3a92764ca8907da2a8a763c6e90dce31d4333800902453b161f68a8694df29bc531476980e61da2761c6f10d4535d6318856c96e7069c5544ae982fe35d256ccad916e605f45744ad982fe05e456c4ec188561722729c5e5012611ca4fac38d083d279e0d68e5293cb27944fb89e102f627d24f2c9e513ce05f451149e582fe05e44f24d75811235d40814ebf8bb6163a75ec5810b113aee2f1864294db08dc5364ced85ce07ec6764eb98c4615b275bca09028a28ca75ac9fd028227ca757c13b142528f6113867f025128762ee8eae940b287451e813b140929be11b8a6e85e31afc1784eb388be190a522c23f14893ac61ad86429d5f0d8c61b4ead945e08fc5184eab8a9e190a38dc0fd1a021b143888b0c89df1c6c2774ea998aa3a9e00d822c9ba306a46e84ea5854a086a751c26d04ce0d741a94ea1838213e40994e9f87120fac1e74e9d83ce3a6e15982229d33154c26d4e8780823a1a65cc04719713a5e23b843d083e0e7c36e86f29d2b126c1ef4d29817a34a2749c4591d230e442184e8f86be30da746c53102b50dbe0db82b506dd3a2e0d680ed02513a2615582269ab706b407681790276356a743c0d100cd3a160c4811c9d071d24392405d80ba04cc01280c09d03017c117802701811fae3f580850f9532661758153193133de20a8cf7083139fe02180689953148c6544e7d8b06162273dc1bd1c6939e631f863d033a066c02480989c3336fc70c85c89cef16bc2c08589088a39d637e87389c1b16442c780531c19096612c85ca87730d942f2809305350ea61d483b9006139ce026809c9ce32f245ea85bf17bd39be03c807d0bc6082c14e4bf197e22c2c1398bf897430c345d047158e161c542784e6d816a02cc03f807d0c4a188c2e84ae58ba62b92735c39d1b531d6c6cec71109953666388875a96df176c32145d18b9e17442e9860a962717c430b4ad596422c4c0bd8ab695a3174c2e64acb95a22b541a18aca96d7162c5b4c7370d852d1e17382f0963f02a46ce4acb80f201ec5658ad495c3160c2c54ad180fa2b44570817b02fa2c7a570cad100f2))) (q (ReplayFast.packedGroup 6 0x23962ef818311c7152c6fc48dd8a96014c79f48db8bb618520c1c1830c46236a0c1c18312a5236e0c1895491b339f46ce873891a713044da48cf8bbe1852433c5db10cd23262ee8e8e83a31904239408f8aaa023a0c1c18303a2188c76a88de91131cbc37541d1830607444bb85dd086e10d463f86250bbe00bc00e85db04320e4424580af083623244b385dd0bbe23140fe8947073a2222464cc6d0e6922265e18575178107460e888891d1e2152463c32d05dd23064ce898b1cee271a45fc8c7119e39dc46448bd927e39dc4b6473591fa23a447f8e7711c907464b881d103061cd4433ceeb1f1610e239ac88903a223840c18867095a259c46281fd0e6a0e6c49f486782ee3e2c21c802f005a007410c811b01fe259c46281fd166215d459641d182ee060c0e88866916f03ec3f948898306219e7c884348307060c7b9818312a91c362768ac4888f036c7a54183888e1c3479b862310a61c34223863d0bba188c2ed85df0836237c4618965030625123cac24b1bd51c36223841b1e6e1c3443385dd0c7a240c3ca88890306268a444c5db13a51e562ef88d28e1b111c79b88e10e1a1e5444481fd073a2bb439c873b0e221b1c63c8f849113111c2ed896690e71d0437547958f2a111a431c4c10ca51e562ee89468e6b03fc7c38e3c89a3134439c470d888e177c46246b583f621ca223c4470a9a1ad41a585e910c61c347aa862d129e18ac20d894d126e25242c283cd0b821d1c39a85a30b662222386c4470a9a1ad445f88b710c60d2c2ff85e9084e1c3403f841b1296253c45e879504f3347c13c48bf82d2150a13cc58303fa17047098278916f218c35a84470a9a0d2c2f4862b0e1a106c45b88f111de16142e087470e621cd445f88ed1eaa238c31688eb079a168c2d98876917f18ac4778b1110ed218e35a844710c6153420d8f6b0c5a0d2c2f4862f0c56188c486896b05ce16142e087470e4e22d6260895890c7188c4b7434b8c9a0d2c2a146b58d6a25523a5c2e705dd1ad635a8e0110a91bf6688861c8d8b346430e46b58d6a25dc47080ff0c4e25dc4ad86291c3a243c38982e70d8e0bcc0f985908d6b111c2a686c51bfa215213cc5831c7a0e5423986150c3a02042f482cd0b821ad413c46c5888e23842a689670df2187c0fe80ff12ee1b1417982e7121d1be631489768d8b1b143888e1d0c4e256a30fc341124e190a267c4ad0c29111e3868e011f26133c425870d0dfa3e4c267861f129e18bc20d894b117a250448481fd010a0b9c22386c305de0cb444444478b061bec3a488b5088d187e3868f9311b6133e37e84cf1c02188c42944cf8dfa18ac386841b0df2133c4a188c112c225a41ce81fd010a1604224c4491cea16320c1c39d010a060a267c70d0dfa1be407f841b10c623641ce874b0d861c3c267861f098218b417981fd117d236631189448e97160c37d87490e9522d664485c090c71bf43c6c62312c91be637c862312011be603f841b11ba160c46c839d116a021422486f90e8a17042f4864d0c2a185c1bb83790c46122c071878d0181216673a8e7c907f3e2c21946ff8096027237ec9551c021bfc433870d1f261c3470086ff108e106c41f885910c6160c0fe839d15da1ccc39c87450dfa1d2e2e08c8908891bfe4b8870d1f261bfc20d88e1128e02143a589668dff1c34462418388921bfc349818302a2150a3a5c1fd073a1d2a7c9ceeb08663e462458f8f892e1852775c02f003a3baa7c5c0bf015e3e2a7c6c0e305b52d165a282669f170b6c61c4eeb87223baa386c35d0e1a190c29e83569f0f1ce439d86c70e223e16179861f099d3e0606b8096991317a424f861489a31c44268474b95da39d4224470d83b6096c6448e011f0e188c7c089710496106c47089671bd61d1c3a5870d0dfa21544a380ff073a3e127c3cf871912096c7c04f89865a223a7c3c24b1912380420d896f11be25147c380ff10a53e1e4b28deb073a1d1c3a5870d0dfa3e16268857b8af611127c1c3a90b1d3e067c08591005a09ec61c84329f0316442c7820d072231bc2194c39891630e27bfc16b0a853df60fd8e1e9cef128c73b4f7b891610ca59fc0ff167d3de61ce8c8c9ea30e4c2498432991315346fe81d183a237e422a858e83a307447a88f6706ba37e422d829d1e4e32227b3c35d06a132267bc80bd038610e46448f669ef305bc1ab4f7792be30bc4ad41d183a21e8c0e886230f393cf62a8844d09b5213603f803102263cf23ffc7ff10993dd605e83829a9b01fc26d84dd072235327b6c01d07221b3627080f1022507460e88c3b1ed90d1e36683469edb3db40ed4f738c46254a7b8c9751edf188c4b94f6d9ec23b544bb841b0c4e256c42a895f01fe327276ac41b0c4618ac316862f12de25744b58959121a130c76a4f6b8c46237a7b4c02d003a04627b3c01d042d02e625780c08047008c05c84389ecb1c4439c4f57892e0b0c7ab4f5d8722163a7acc1ef0b213d5e136802f08713d561d8858e9ea70704079816e9dab30bc1738585192d32766178c9d1c39393e07084bc97ef038c1714b9197e62e442bb8bf698f303fc07e87d88d431a8463c4de9898637a464e84ca99b303fc07e87cc98db31542094c39892e18620e8c1d10a9a30e25a2c2b71eb907460e88e4e96830f345a04b3f8d8e2d1a59bc86901fe26c2597c1b90181) (q (ReplayFast.packedGroup 6 0x247e0fe81fb10e120ae48f89bd023e20aa4a7cba5177e16fc5db4943871e0f8248ec2bb070523a61ce88e891df02bc2b748e9873625ea46cc4c3098a269a38cce831865179e0f78ca6888b179c22246a98bba0ebc35446858aa6328a30fc053078600bc10a45e78c3e179c59a461f8bce250c2f388d90c3e25bc34285e70b0625cc4648959121a251417387188d0b179c46f461f8c3e154c2f3897712ba058c78c835f06a63d24324868491b3187c2f3896f0bce0d7c0878305190e058c0a881f30b0625dc4ae888f11b2162c399871f1a1a23a246cc5b10c5625aa431c8630e65187e2f3861f12ed13461ce84d115d9187e30f8445888a179c4b2461f8c5a187a39ac6d70cb1187e30f85e70e6a25bc46f858312b2230c26081fd0c5e243417386210d8e23bc17747358bce254a30fc61f0bce0d7c4b98953119225744ac896f128a3bfc39a461f86be179c0b18c870c3e230619e8c72909b0b9c3ad46b583fa1ad238cc41d1181179e22285e70c46259a2f3c44506be21342a98643123a179c31188d912be251c4b8841d0e32189c46288e103fa257c4ad85650ab609e41098bc48e33257c6528718918313144604941891e159a48ec84d0aa60d7c48e484d929e25041af86231099253e31188d892830d7c2aa891d9afa3d6a46cc6270d09230664b8c2e8d6b1ad445d47238aaa35f238cc35f128e256c4b88807109a1074262855b021e3ddc1808723066a1c6464a890e909b251c4af8971100e255428a87348b87160c2e146858a9e058c1af8e010a8e213448e44f18d7e1a12179c11f098a156c68682f309e1129e24a85668173129c05c479582c6151a39ac41d073a3bd46f4870f02a21d243ca835689df13142ad84ef1a191c561ce88d88af70cf4180444591821c544aa84450e6a1c544b0857b11c225c44af8947083a189c4ad8c9d122303f440348f1898236a238ac6230af5111646088f112aa23c438a873512e225d44af87a1128e1114488893e91e323047b986230e2a1cd43cd896f12e625744a28445122224f238ac35f13261cd446081630a9e23c44a0894b0c86187c78c80f71e6e242c4a889571006156408f8b0d0a0e130438a4817902e25f4287880a91e30d7c0b183570a9e190c478884d129e25340f08635138f02bc2b648f18a9e151479d8f391e6602f4478496186be058c700884d12c225324e1c519130526e605e84b693470bcc617491186be24442ed89411d7e268c2c849b5892a10d24d1c15f1a1d26862458434933b19c437248178a1a146440b49938216083c182498f9ec618ea463c2e703ee231a4b4c4c50ab632524b0c6290af525361ab8e1b06a515ee2bd894d12e5253e1af884d033a39e405680af06a6365c79c8cb6929b153c1af8b6e8df71254219457b92ba1cd4460835f12a625cc4a2896f0986250420e815118661c9437d8ebf072a15ec6f449418bb62502265c5fd09561852222c4c3083a144c1cb84a30996111437d870e8a6b130c29a494b8336067c06980989293006c01783c0928718bc4bb4941990e164249bc515124f2034289881c923b12542b646098c12207428789a6922301ec01386c0921304cc194435580f601f41aa4903815e159a480c07b00f2067a43ec901065e0ccc43e49018fea0cb43ee48ff86be0d4a478c1e1033923be7c4890c91db0adc13348eb838a2132460c35f0aa623045b78f6e919f0e4421948c18aa60d7c32185db12e922fe24d83dc909b072c1a947358bc23a3a30fc37506a513be391871919290bce38c872284f309e4011862312e109e6011896e8433177c6fc418389163d74219402383060bcc01184350916125c10c863d0c290866179818304f2008c21b802d086a02f431386290272125c312848b11b60e4400e802f0c46106c30f84db0bbe1414291821909de1cd446088bf03fa233c42689a11326128c5e048cf92222624407855b023e2d52426c93f1cee251a277c8fd138626e44e7898f123a156c262858505ce13ba011c0230bba1544747861f087200bc016801d10990bce13c862304f2189417948bd823e2b32179c1830a96150c7a482791eda0bcc219848b092e236c7a888cf0836259c45e8946919f148c70584170d9b33fc30d461f9bf23e2a179c8e104f218942ee81830a963d2413c85430c86109c31488cf0bba152c42a82f312ce1b3426d88dd0c72077430f890f100e07f40e9832f170d233e22686c51b6d112615c861685e717742a583bb0b2e2374366427991be09e4179843712ee18bc316801d005e060c224855306be190c2ef85db067608644b2895d100a24344ac88c3065e156c0fe8bba889310dc21a802d092e122c05e802302de233c224486783f6223a224c01d005a00bc22486c085e7237c13c818312ee17742a886431bf2219c4ae841b0c5e25942c18341121a313417381fd05e61c8c61788e98c5a2562472c02d003a044a471c04901aa0252360cf2f06ad1126320884c85e71b0439882f311d216321a5c54b09b6382c1c88051078509e613c818306960eec75f434b830609e42ed8f930bb6238a13cc18311ca237c4b284490a96150c0b4879b1186109c2ee807f083625dc1a585e90bfe09e2224c1831e92214c0c1854b1e923dfc4b2858311ca237c20d8945118602140fe8449072a3cd427081dd100a044c0e988dd15bd23a61ca80f709c1) (ReplayFast.packedGroup 6 0x33927eec0d91a893f6e07481b5024532fe07481248b1332fc2c44fd9854a088a7ebc65b1dbd3f5637186d89f9f105420b8fcf1fa711846ec485d836631b2422c85d01fa21127e8c4b30c393f3e06b80d1082d3cbe01e8f2e996b033c65a4fcd84ba098c10a4fcb9f163ca430b4fc986ca36ca7e3c4f318d5358e00d8d629f8b012404e4fc38bc616426dac49d1b6929be5378a4c833b18f431f819c9f83152c3214d6d8c7a190414d4b6d808235b2569c05109b514ce2628532935f26bc569817d16d90b4613b80c705a13efe2f085969f7b03c42a149bb8aa613824d7c17f15a520a64dd88290a1626ba5e6c2b104492e8e162822c973b13ac6fe4b71858609b2595c48d07c508f65958b71047a2fe411b8bdc96e32dc4122823b17952dc65d5823f173d2cae5958249048e09045ce4b2b847a08e41218bcc847b2ebc5d1823d17792b9e2a884e295af2b5c0be817915cd2b5e56b817f16e12c6658c8abc964f35a4592c01d00cd2c765618b1d02f62caa58bcb1702f62c9258ccb2702f62c62571cabb15622af424381e707120fac3b64ad395c605e45694201840222c2438c8a710f207f443848fb83ee07e447d420193aa16c44ec4037806e09dc100808a9437286c0a1814114ed286e509814b1435282e525814314153eee18e82329f7303b40914fb78baa343469c4a93952614c45464fb5892a3a427d9c52f02dd3ec618881269f5f0f0c01681129e1b0ff47864fad8916233a7d5c0191f553ad60e48136828f051c75a4c6f98de27ea65ac2a9196a39d240ac8151336047c4894fab805a0f0a5a7cb5106162d3a330c6e10cc136f606e8dbc8cd303643344fa983e20afc1164fa7846602ec09b4fa581b60ae41714ca381e6328a08cc04302313e8e249839307c916ee2ce85bb1d393e866f383d11f3f0034009821a9f3b201c0e988549f37151c2a185931f330e4437d4889911217aa7cbc5d50b953e5624485ee9f2710ac6ee4f9181de04d27c5c2c704653e1e0e3813685e303f41784f8588ee12927bbc35b06093dce24a84309edf15442394f6d885e150257cc05315f13d8e2d0859d181d3d5e2ee85e505b938fe06784a484fb171c7ab860f0586171c24b8e3f04da09a4017827d0ebe10ca7abcf2104f11e0603e8079052a1e027aac43d1e0d3d361f2802f063a08c27a5c1b509d231b27a4c4851d3d3cfe23c84eb1d3d018e06e805b0396018a79dc07d057e030279cc47f071a0f3a6e1c3fd1b853cde07581a502ad3cd62e482689e6703cc7a34d5f836a357a797c38907d613241cf4f1981ae122c2298097003a10c2788c5f30c2d3bfe2f985ca9deb152c2a14c0186223002680cacf1a013bae5a38acf959e387276ac5e30b1d3b1e36e83a09bdb31d409147a182c638041af8dec8f371e6c31187a09d5f2f4c2768bda8ca704ec51f42e985d2194a741ca530b4229ca73ec5f31e8137c61ae8df09be717646f94e798bb60ed42c74e778b52270a32ac1e70caa3c4273ac2a91e9937f609d8dfc974b174c5d247958a9e1e52354c5510d5138fe2e38f569c0b17847024c5d83963172045c0c70115021e062808682c3153c0b04dff8bc637fa70dc35b0601384e2a584da82430154090446d80aa3b1a235c46d0c7a11aa3b6c5a10eda3a6a6fec1a718d9279e03989e69bef014464581149bd30d843214de18bfa37da6dac2bd1c8d1b1636286149b3b01e403f847092c301ec03c80a9016225826cbc35f00f601f405880b31b2e0d526b6c0d10131347e1d6858e98df04ec508438183960e025f6c0ad1b692fae0dc837e975b06f40cb49fd94663abc4fe4ba7875a13825d2c5f10b952bfe03d807d06ad2bde5f58ba504ee2bda57cc07f18dd2bc65788bed15fe09d45d64af195e209c413b8af895e32bc41398ba69a33123c2b64d13815202cc16d4d118b5a18c4635416182c2150a687ccb70a89343615b82bd0b95337e2ed85910be2390c2e54c95992a3d0a66ac2b704c9329e0238068937302ac4dc4ca3838204ca598c591190e2cc2589c5db162529ae5358d94993b00e46b64c9786620ccc46b4c958bb638345e14c8980563782643c0530b1d31be1c88030989b31345014c6d81d2048a626ca1b187304ec51d42538b7e094a477c0ab11dd04161b18104986f0b141174c33859218325e2c49907bd2f0e2ed8f410b9e07bc59a4bc199aa0ca246cc54f02c223644d5c6fb0a8d23662a789710a8610cc0b08c6e91a7236446989aa82bb05742a14bbf987210d2082cc3d020a0c024e9c9d3148d2d561f88a72966b173c2fb82649663173c6898590965b06343214b0d867a0bfa576c04d19bd29ae05680af0c19274e4e98a6a927324e42e54adf891e12da566c60d0c3524de49b861c93870b1c1174937896e124430b4927926e270c49349d3846e294a4dac10f060d26ce20389978c76209631483368a27265c28989b2904720942ad88229353237c4478993866620124c2c90d111e0cc4402497d9c7e09241208a5090eb21f443a497b8bb2190a28bc51714d525c62a7854092c307840cb493986ca17642e784970b1e0e4449c83650bb230da49cc6430a9e10c2357c1eb0d5d242619f89088a2f08fc52945099272258428b8509104524e64d4881f0a22261240bc939102d25864c4850b101d255e4d8882d0a1626fa011c9b50045254605680ab0705)))) (q (q (ReplayFast.packedGroup 6 0x13ac09349e9803a0f7a4bfc053078d046e028811a8fb710f47c247ad80f21eb414e47c98fb61f8407f87c892fb341c25249018876359a45bc1691e41211e66b846d00220f3a405ca7b14a608ec52347fb9486091c53147f598fa070c1a847c793e227ac11f89e88a2f25f428b8a7a8f8b3ab451f47c398f222dc42347c181ae118c56f47998f321f723dfca2d047628ba3ccc1d3106515ae2b5879901811ef617b83368f7303846a0475993f6281c11f89f882ab29bc3ac81548f1313241f5880a82b3161c4bf4147828e188c0ac475994de091411d8a5089f7174c68685f70c2d0566313848f18ce15b44dc81c51f25051e0ac84fa827b27f40a389f7027a282227dc623127d05662e9861d0eb21a3c3cd85d30c2a17d437e861d0be213ec0ac87bd0eb21e2472386230f821efc1f88a390f86072c0e28a8114521ee43e284d309ae15943218547140214bc2e3813b02f2356c53483cd06861f4c1af87fa8f8b174c30a85f109f605643e181cb0f821efc1f88a810c3a1bf43de8759038a28a429387b989ca147c3dc8a5d0b3e0ac41888e8b0d021a0c65e86ed1d12089c53480130b8e0f5c23f8a988f87189c2e986150bea3ae23e0c7c10ba618542f884fb02b21f0c1f88a188f87287c3e0c5d30c3a18542f884fb02b21ef42fa8623039213d42b647bf8f36174c30a861d0be213ec0ac87bd0eb21e2431187bf1506361c31489508f7f174c30a85f10dfa1efc188830d14c63eec53d47bf8f36174c30a85f50dfa18742f884fb02b21ef43ac87891c8e28fc3df8a7b0c5205043fa47bf8ba6187430a85f109f6056431c87bc8eb3174c30a85f109f605643ac8ec48f7b1a8406d8067008e1ef41f983ed07e230923dec7bd184e0fac61547bd87d20fbc61444fb89f638a20acc1590eb22a523c4c01700523f843c483c48eb3174c29d861c82b3174c30e853b02b11a3e06d806c8a77036c03541598f36174c30a85f50dfa18740378e470be2188c3508a8f146e0fdc5428159019a15ac2b28f1b03920714272851f14fe285451387b901da29643ac831108ee3a2c546867b0b8e3a4c3458a6713da05ec6c641598ba6188c30e86150dfa17d42f8879b1c8e28dc297815914b239943dc8a49098e147c26b856d13fe068c0e481c50076285451380ed027605e476d815682b3174c311861d0c2a1bf42fa85f1151e1e6c7238a3702b214ec0e28a908a7716f451385470856171c53381eb0782147c26b856d13fe072c07581790d1e29fa1e0ce0d077d056606685bd09a61eec3dc8a8d14b211dc3ac852f0a9e153429d83bf144e3c8c6df81a500a633ac72183c113da0d041c3817b084a331c0ac47598ad6159478d81c9038a139453f8a150eb2289a3ddc4550a723ed23dcce651e4618a411a801b005e0f123dac10f06c6154c48047b395ba2c723d7c07900fa362a3d6c017004e085a037c06f0f3d1eae2ee8614899f17742674799816a02c403f807b1a1d01be03780b5005231923c8c0b301520b6c7818de88f17179461d4789816a02c4591851f0acd01be03786290f3d1e0e51b859f145d1df603e807b18f91cae56c8b1880df1e7c58f86250f32188c03740838bb6185a037c0b300de3f8405a860d004e08d454b859f01051ca62ef835d053517465578587157501be58f806f0f721e64311878880df01bc31487c682ab2914521406f8f721ebc03787c5010702cc05a80830ba21832041c0b3004e08d403f8a5b08fe01e44f4807b144a01f45278059016232dc532859b0f7e17342ec85d70f161eb41c18155010a020c6658a5480df02cc013823500fe01f4037872914b632dc532859b0f7e366c3e047298b3e1caa037c06f0b3e1eec3e187290c4e1ed2394c59f0f2202c403f8079004a01f427281390e521df408f89e3141e285c23f838d07a21bac3738cbd0e0a338411f87c114222b946e68a19019210fc252406f80de1cae31187c28e5316d43c1415580f62894058802501da04c4506406f8166009c11a806f161e2832037c0b3004e08d403f8a5b071a11fc03c89e900f6289403e8a4f00b202d4058806f01da06b43948a610c962954156834302aa13942b3852f02b61a4466886f7014e109406380c90b7a29446e68a5c82ab01f4527807b144a29541a182ad035a03b403f8a5b08fe01e44f48059016202a4037872b07ce3ce437286e70d16199c0aa80c502ee0764517472b8052005c39585af07e60fb43de87b314be295c28f83c48e57188c3d5472980f628940d6807f14b60e3423f8029002e13b4298855d0e561ca437386f1079e107c1f383ed08760f0c52b45d1816a02cc03f807d0ba11f162cf87c4996f293c2df8a648f7318943dc4a938dce0f42548c6270ad91ee631587c68f6301f403d835b06ad1ebe3d886250c561eba3d8ca911cda1e263de85b10f111ebe3de80b5016201fc014801700f61ee465b856b0a9a2c8c3d783c70f620e7454247b980f6289c03f8a930a921ee2736c623016a02cc0138e6d0c52183411a8a97952e167452c4a918f863fbc54886270f6a143c3be4fef8f0602cc013822f14b2090431c8a729fdb188c312860c9fd717842c84473895a190431f83b108e6165c6758ce69fd317842c74fe78bbe190a7f2c03102d60d4a7f1c02d04ba37cc6df8c7d092e05ac2184fe180fa01fc6df4fdf853a035404b4ce584fe) (q (ReplayFast.packedGroup 6 0xb14060849b091a3c0c30a8fa4951b13ac0a28126800b126c06c805b00fa39ec1618ab90182352415881bf03722aa45628aab062238cc0028681197a2a140f3822104762b1a002ce8b1b7613945618405000a007445f4a859a7e2aba541c599057e2acc15c8ab5058e2b2402a82a11cc21cbc2f64a3d8ada2b1250cc2bf156601d415c8ab5058e2b2402a82a1019e11f450c866c8a270d0c0ad400b8366015418880090cce33c467a800f044d0026004800b14790f6e56480bf015a11f4243848909062b0455e8ac5157e0f6c2798ac30a262e9425e451389e60f6c7a88c7f1ad6157c31285129503069c0d48aa906422ae2435c4fd10d50396166849f039e07fc0724a7f958229be06e89e094d311f45604a67869e072c711476d81b22ab406e8ac103ff10140ff469d8eda1a72532c5bd04d91db63198e248d3b38ac0ffc57d1585000e27282b301ba1db45328abd091a000c53380ed8b3a2b1a001c05b0d461a9c674869d18ea049c091830f0622000c0768e33157201ec6a281c31c6a2abc0608ab3057607fc55a4a679d3a35145574a6589ca1db406e82b30b42299472b8345157e2aec2458ee894cb1ba43758c75197a048c00782228edb0f9c2018409157a2aec1c48487068a1db4374800f1bd9295602d84e51552069c5228c4315762954201840d158e2af4281823f068a2ad43748d8914c9295606e8a5500cd299663a8fb1157129560228aaf046e14ec55a4a4380b6036c060487380ea0ab4333486b8b4a3e8a155c2a505562ad46978ab28e830e4c61f46db9a2e2b0a369c321156116de1f48abb008e295227bc59f158d0086092802087df2acc5578ab5052a09c41f74125803600bc09280d901ba0db21f7c24510d50db65618ac1048715f45564125880a13dc1ee80af00cd017e12181251562051402f836d0542029415182a705522acc55c8ac903e2278436d8ac107de3ce41ea8abf0b32171c24b823518660dd47af405f80be1ba463a8e8b13d6049c5558aad036606d403d8ab9158a278416280d900c6361c56385b715810db60928ab113c205141b6847907de033c1e7800d13be103c556436d828a2b0436d80a3090e12140938ac9158a1a041638a430da60db455c46db9d3e2802092c145054a0c3c36d81e71e3a2b2478b86a70d5631d43768e8b13d604940938aab155a00440d981b500f60f3c55c8ac514ca2784164806315811c36010822e8db70aa42438a590b420c3c11286a70d5631d43768ecd0249181e00c80048b730e24532847900de16dc01f8587156a033c13e859f15620b1c2dc83cf0c0e125c55f87db1bf63d52303c0d900b635240608aa9037e1c322dcc58707121b9436d8f551e0e2afc21d86eb0e8229944f085b7007e125c55a85b90b362b242cf8ab1058e017c373806f08f20164067860713c2036406081a3037a199c1538ab884fb21cc1e8403f881e2b0c6298abb1a7a2abc01f85b700b601bc6da8ac5057a0e2406c8a6508f201641718d05037206ec0de8aab155201cc07684ed079e1b9436d864f1eaa07a455f827d156516de2078ac318a62aec1c48a6515920e1c2cd8e31156a1bac69e87410ba216da207c0d90796127c2828a67081e01aa533c04718ad29961f783e913c2298e5618c531575181e2cc8073155601dc55f807515660e1c2cf8ac91562125c2e386071ebe10d4648853d043129862cd8abb0ba20fb4718887390e616e252ec38d07162af455d8a5b880201b210dc0570cda086c37b80130849295e03a8ed08e9f03743a783e71a891d3e15984870b42296452b874f0bd9296611f8ac694af168424386e719ea0f440098e9a94ab0f9c0344a51889a3eb2527c0cb035609a2524c05b01ba361c522c06f158d290e23f8479157e2b0403f8062945328a45598ce10d561b542f585bd0b7e2afc51dc53f18fd28a624c81cb00b638d406c8aad034e2aa427e83251c5909a62ce823f054a061c03a807300162acc5558d6104460d3c160826f0d5609a436a81b78b7a17aa0c3c2a500ae086c3358ecb059e07940f5872f155e09bc55985eb1dda388464985bd0d8101862ce80a303460a945608387157a01842498393145206dc55c81871c6a2acc67086ab0e121b5471f85eb087616f421941b7836e06bc562853f155528a61c98493189210e421d85bd094a35e43978706830f2b041c38abd03460a940c38aab035a06c45548ac509fa3e8c513c633026d061e2ce80a30a7e2b140da81ab15522ab407981871c9628965598ce10d56286636a85ec830f061c7008cbb195e2adc1808a178c4626a250ac5a51591284656383878552033c23c805907e2284473a8249047e09144f08ab715622abc69f8cd3155a2ae40d48a151c620e1c006838d0cda1c0455f86d50aee10ec6e48ac50b7a1bea50aca111cea091455789e104922adc69f8aad047e2ac46698ab90352033c15482d304de11e402c86eb0dce1cbc3338dc900ea16f46488ab29423166c15484790ddf1adc37785ec941f071c09b84f515860fcc5634a0198862aea4ffcac70d9708ec69e8aae868b16841c4848707ad07fe0f4827103fe342c365834493fb013c08a49af935e2b52358ceb71475094612886b11d1527ee00d89f9815631523fac35d0fe9207e3e1881e82bb153c0ae49f193e22d0c2208ac093e3110c21e8abe93db0e2471849eb834e) (ReplayFast.packedGroup 6 0x68c158866719ea089455e83110016089c272800f0fca04844bcc143158502860528ac11136089455e812f156202f403b807301422afc55583930382070c0e28aa915722b1400584e509d20f742028ac29137033413e489380be2ab243fc599044a2af40528ac113c2017c55681ff044a2af405e80ab164a0f7a386c3e91b0508960528ac1044a2aa40dd8aad07ab07241f94225814a2b0423c812f1562015c0d182291586001455680cd07aa13b456281cb038a2ae455582b100e6199c37389e1044a1b2e1f3840b158e34cc55d43d5814a2b040028aad07aa16e655c81cb07e715dc56243d5814a2b040028aad08f203340978ab1056213dc0054005825e0012114c12f04522ab4002c00513c108a644d80a5825e2ac44f08ac7014a2ad436589e100be2ab44498ac307e61a0c3868aa904522af420185b88453050c0978ab113d608a41ea470d814a2ad44f0887f158e04bc55880ab038e34f455c8aaf18aa0ac40f3801d0e1a088a449c0a5156a2784206853a90ff1aac1f9c6ed0b722b1c4f0812f15620f9c206840308122b0c55e8abb0b3e3c7c27384eb07e62b12052cac713c2017c556812f1562068c11f82a5019616e41f3840d080610245618abd1576167c1c48fa1014a12143558ac50dda07241e984eb15511c362cc859f188a2af22dcc22513c10fce0e48aa8844b02ac03540a5814a04bc558859f090a089456281c903962aa41eac31115710c6e13684390682363a18bc0cb04fb2ab4115c05f13c108a60d181c70386072c5548e331dca2b12097c229015602ec11581bb155a2784386812f06362adc62a801b045e1f742cc80ab18aa011c55d806b07ce01140a58ac31b7a1f945608abd158e11e41c485d104f908ae4f083d5159208a40558ac70b722af42cd89790e1a0c2402f8aad07aa2b2455481a3090e27ec1868ab501960aa4449887f15720c5c11543d5845202ac05d83f3045e0f5473b8599157a27844bccac71552017c62a806b155a011402383e702862aec2e88ac31b7a0e24560847904f90fce05583f2845702ac1158ac309d601ac55e8403113715f4560422b8e1a2adc27280bb0fca2af41158aaf0c66397a3f2c0bd0156101477c80668e1b02ac05d8ea884531c3411489e08e1b02ac05d822d07e7006c223422987e602ac1148ac7061a2ad4122876f155d0fce05580bb0e190f5605583d513c22b1c62a8cb9008a164c2e887e487ab39dc55e80bb045e2b1c56183f3045a0c242cc80ab07aa2b140e481bf15522ab44f084eb13d6315434180470dda3c7c55d43d59cee2af405d822d090a139c1ea87e3025e2aa21eac4e9034602ec117822d1cee16641848abd158e049c1f986830dda13b41ea489383460ad4243887f09da2b140e28aab1c6601cc090487f88da277c03a800d15660f5c2cc8e688b770c24116444798aa2782207c49b07c90c860e38138863b07c47d4830d857218cc117425181b60ae4386424781be3522115c22b1582017c2bf8aac84571034500839503e62b1c2c9824707da399a02fc31d0b762af40028ac700de016c1288ac3081e2b046218abb0712017c69f8c570ba2006c00c8d4b155213ac186822b13862984564422b8456164c6e9850311350c3656385bb157a0c741288ac3081e2b046218d3f0ba200147d484470b260fba02fc5bb157a0c741288ac3000a0c8455c8ab700be34dc55484eb061a2204313887e80bf2b1c18e825115862adc2dd8abd081e2b046218abb000a0c8455c806f00b60c2469f8aaf00be0c9c554405f836613ac546805f0d062ad437682b91e92374c562431d958e0c7455b824715090c76002831d158d16ee0028ac70b76224c18ecd3f155e091455a831d088d224e2dd8005158e2adc1238249155e2ad42d58e648b772b1c002805b01b216ec56281bf00de126406082c71a4e2ad479d8ab31a7e01ac5578295080609c430d886e8e87100c5928c448b77094456185bb0e8612342b88ac08e870014563806f01b2016c6938f3b0ae22b042018c431ace35142e88fbf07dd16ee00285b9817600842d5822e807f0c4469886ab0dda13ac78f400595622b1c06c8005159216e455a8d3d00d6315455783e7008e08ec01f45b98b722af4563823f01b201ac69f83e708022abc01fc5d10b7500165588ac701b200fc55a823f0b722af40028ab300d634fc2008aaf0ba20a5413883ef0b2e176c43745b9958e08fc1288ac3081e2b0462183f30b3e0a9469f8aaf0ba2079c3a14251958e03646de806b1a7e2b042028aaf0b722af201fcac701b209446de806b1582101401f8abc84a32ac444983091586016c563806f1b6a2b1415e80d905c6326c308826f158200fc55e849b000a39245218d4915662ae40dc8aa903d62aac274825091272b0c02d8ac700de36d456282bd01b234dc55484e905c6326c308826f158200fc55e849b000a39245218ab3157206e40f5831104a22aaa190c32118ad16e62dc840f14c50c8656382c5003608b41908aa9061208bc2cc805b01b206f400b80c108ea011c55d8045155e2a3c55b89790ba2091c2c98abd0b720e241f68ac107a2224c6e986e9081a2b1463a8ac3036a2a32547c2c5062e3a9c62b497980b603640de806f058a03042468ac10936124c55f8499158a2a3c30d85711586314c2028abb08d638ec1fb8978951f016c06c81bd00de))) (q (ReplayFast.packedGroup 6 0x56c55980f31556103c55e84990926126c5628549157e2b240d885310b7e0f0c450440f88462b041938ab10692056c559840f159212742ba8ac4881f07ac23a80f315560aac00c8e9b0b421aac52b86ed0362103c562838d092a2afa211c34902b62acc23a80af03aa2ae41938ab101e62aac1558025091a35542478abd15922b142d081b114ad0d2605781d515720c9c55880f311361bd4560848f091615241a48aab11362b042458abf091e2b14298848d159216b4558889b1582123455e85a1113d0d264f08da1156e0904563415b81e62aac0ad821b834a09f20adc47503aa2ae41938ab100ae03cc555807305560064053866b0cce19b4668872f0dce1bdc10d8ac90846124c55e85a1081e0e2455d815b0b7a3724563415b81ce00b4015826d04ce0d041a4815b0a5e10dc2f284550c85103e23a80af081d108e0798aab00e60aac23a83271562015c0538cd10cda1bdc10d8ac90cce1b9c05780e7003200ac55f83c304da0d047468ac509322af42d0838d081f0f444f083e700cd0f0e55f8ac908ea01cc15580570cda1bdc335872f0b7a3d041e18531158a126455e85a10bd50f0e23a802d00321094211838d071610ec55e8abb078610044f0421b88ea039c015849b093a125c55e8ac5157e14c4746838d101107561938ab100ae03cc55580730556039c0158369035e075437a875119a2086c23a849b093a125c3368abd158a2afc37b85311d1a0e341a188930849086e3a88cd103aa1bd40798aab035e0da41938ab100e60aac012802b000a103c2cc85a5157a2b1c159850115663a8c27f85bd0b8e2b1455f84850a62086a280c1af0556039c01681eb0686295c670815b08fe1a8c2978abf19d210e42de82548567001411f82b3156913fe75186011ae9103e012801f000a03043a88cd103aa1bd40798aab035e0da41938ab101ce00b40158501081e13fc55f86af1d4631a4559852f0a2513fe01681d5081e21ac55e86f501e62aac03982ab035e0c9c5588057004a007c00280c10a0219b437b838d09fe191430644ff800a16f4212852f0c8a13fc2b7440f83aa1bd40798aab00e60aac0d783271562015c0168025003e001406085010cda1bdc3a88cd106d2039c0158ac50fca2afc2988e8d06862acc75185bd084a0e3420747e595563944357c0570b7a171c3578ab28a031f945628485081f2af4280840e8fcb00144358abd08f22b043f2847f157d1f963f284b10df617cc27f856c90d713f4207475183aa1bd40798aab035e0c9c558805700e60aac00f8025000a029c23a80c10ea22b144ef847908ee2af44358abe93bf07540798aab035e01cc15583271562015c37a80a7004a007c002847514fe03023f2c6450c151d4623d8a7e8deb007c01280050186226c0608491158107560798aab035e0da41938ab10556039c00f80250056001456487e50186226c0608ac1091a123c2458abd158a2afc2d0853103aa1d4437a8f950ec6224e2de8ea31565075644d8ac1091e2b142458abf0a6233440ab817703aa31ec55647e5959203cc55581af064e2ac402b807305561f9443f80a70cce1cb4373889309ca277c55e83451caa2aec1f38ca713c1277e27280f3155600b400f8025000a13f427c8ac515861d842b8852f0a622b0455f829901723122449c0f3155601cc15581af064e2ac402b887f0cd61cbc65e8893158a03b41b48327156203cc155802b000a3e542de8ea315663a24184813691270c9c558805701e62aac03982ab035e21fc33386e70cd632f40168dab157a16844498ab706163c241138f1d14b2004c5578ab513c20f441f38c4a91270c7c75a487f81e612242438483158a2af455f8c831f451f960028631144d0c9e19387e490131094369c34114c90aae15586d315910aae15a8ab905420aac015822d06460aaa3f2c02b045916de2db89e08da70a84155869d8056169c11742ab95620a9455a8005004a0a8415582b394862782155cab105662b2424e8ac5003e0aac56085b993c215dc44942ab85662b240028491055511b6311833c87ab015402b86d31551094e55d8abd071211e402c807f07ce226c002849504a62b241ea8aad08da016c06d8a431a4e34ac15d8ab115662ae42d081a9152621ca236c49f08250f560028d0484a7125424f8005057a290c20942298936001415e8a4514850896164805b000a036c52282e3070617f406041a3857a33ea097c2af04a5049e23683ce814b03740354003958e000c1c9838f15760294560846b13e20fdc40440a58006037459240038932017c55683dd09e62b0c0018ab10afa02945604121800a0a84154812e814b2b1c037805b000a03746218d451e76349c2c985d107dd000e563812700062b0424c805f155a001403780a502420a84152812f94862ad2090cbc50b3212641ee84e509fa2aa40d381211572226c52b89e715661a74555412780062b045e2847d142904861888f151799029611d823f155e312c55a400380be2ab424c83dd09fa2aa40d384e5178a166402d800501ba000c5648a49158e2ae403783110182049c16186811566028665e8e888007017c5568aa9034e2954001400593c20294560800508ee2afc23d8ac5044a2af41148ac3080a3f1a002c0a51582001455685b9014a2b0443f89e1000a2ab405083d5155102860978ab100ae0294560889b0142) (q (ReplayFast.packedGroup 6 0x3845588009158a0c44053c0a7025a2b24121849d09ee0aac0708ab1004a0f0c3b5412d814e03845588003157a018455480550556168400f86670ed633d452c8227156a079c5578d3d13c1007e0018abd01c22ac42d08009158a02e4555801f004a001403b8797157e125429f80c10c5623ba070c12d01c20ae455a831700c22aa41628ab903662a0a070c009158a04b415f8ab3058e2b2403a82ab05722ad418b8061155201541628ab9036619b437b8187017e039c015800501c213942b3418781722aac0018abd0a5e14fc3b18abe825b04b434e8ac900062af4015822d158e0c341c38ab4825b0024562801f004a0014560848f14de0302076c01f004a0014061889b0182123c56040098056002455880ed058a16ec0048ab101da0b140308aa9036a000c55e84ed0556039c0158d5f0d061bb40968cf1001a0f5c2cc8323046904b6015818681db0024558802b01da04b418b8ab50572061e0c38599045d04b655c8003157a039c0308aa901da357c34186ed0cfa002455881b509da0154155802b19e221cc0068ab307ae0afc2cc82350c6a18bc3db40ed80122ac40768ab5062e0c240308aa9036a00ac1188a83045900260308aa900120c441348ab88013091c55a8003157a089456485a1025a018455481b509da0aac0738187001233c2134c247156a000c55e822515921684096806115520014184830f156e11b41c1412d80062af40308aa901ce0adc15d8ab315720c440968d5e844b091c55a82bd044a090e05c8aab005a00ac03a80771566090c55f4225848e2ad415e86f500c22aa40da8003157a13b415580e719e20c2418889e1044a2ae2123c061155206d40018abd09da015415580e700320c5c4f0805f155a09a4564824719ae19b40a186ed06372b0c3658068848f00ac03a807715662afc123826d8b8e2dc2134c31700c22aa40da8003157a13b415585a114b2086a123c0b91556000c55e80611552039c1a0834f15720c446af86cf1ba1090e24b85c704da05ac21c421b9bce3e7c1eb418780062af40308aa901ce007c01280050186226c0608ac1091e122c5628757157d056e32588ee800727840ad859904360c240308aa90056017c55681a700062ae41888ab1030e08b42018a191581000e0c380611552017c55681a70006056c00f8025000a0f64201876d15822b1c060889b05920aec1628ac9156a09a45584187803201a2001c061155200644f082431572061c001424393c2028c0ad859904360c240308aa9005a00ac1888ab10b523ea411683db143230fc560400393c211d40ad802d003e00940028003018238d416483db159230fc53440038eda03740018ac108f62b120c3c18700d106de0308aa9003e0094002824682b700b40db83df0486056c56042479b12038c55c8d2706222ac2121c9e1005a06dc1f285b9158a13cc561822b80be090a0dbc06115520aac0738019015e11d424c8493091a2b1455f8ac1036a01dc44d824719ae08ac0db8aa8848f01845548499158a00b427284e907c22b0c20289e08437018455480550556039c016821b08ea1264249848d158a2afc56081b500ee226c3368cf10e1213942748ac3048e0f841f383ff0fb62aea123c21b015e00641ec822b80ce278210dc02d00ca278402f8403080a0db20eac1a704f906de4f0818780be10144bc8aac82b7100c4f0412d8cfe3a22076c2b9005616ea05cc151017103866788309046102e603080f4814f0064056844680c3278403080ad1b3d01860798aab005a007c0128005064e2ac40ad80c10186103c1a48ac9025a2afc0db8abd014e2ab40708247156a02e40d88ac509fa0f741f38061158d02e6012801f000a056c06080a7155a38e41a48ac9048e2ad423e840f0186075455c8327156203cc555807301da061a053c1b7157a0d245648025003e00140ad80c1005a029c244847d10fe2b1456084fd1ad218ac05c84b31cb5029e0798aab034a03b40968abf06922b242078025003e00140ad80c101860c9c558805700e60aac073802d0056029c3358cd10e5e295c2f78ab30b7a0c6a076c34915920c9c0768ab0836f04b455f83491592103c012801f000a056c06080c303aa2ae41938ab100ae03cc5558073055600b42d0848704562ab40d2866b084a1cbc0db8e50825b0d24564840f004a007c002815b0182030c0ea8ab9064e2ac402b80f3155601cc15580e70056120c0968abd0b4208ac55681a5014e19ac2128a5719a21cbc5628ab31d1a1b4c2f7412d825a056c016821b0c560f9210dc3491592120c012801f000a056c06080c3064e2ac402b80f3155601cc15584e519062b140d88531014e1cb42ae412d86922b242418025003e00140ad80c10186075455c83271562015c0798aab00e60aac073821b157a108c0968c83070a2b141a081b1199a3a32211c21b157a0d245648483081e009400f800502b6030406181d515720c9c55880f315560aac073802d07ca16642118a3c84370d2456483271562168410d4349800a07541a48ab88437103c012801f000a056c06080c303aa2ae41938ab101e62aac15580e708fe108c562821b084b01cc3b58fa10612283a211c05700e606c43b580a7061233441c283411d19103e012815b064e2ac41e1c2b3158d0d2632383250705056e1938ab102b6296455a89ff13c1056e1938ab10692) (ReplayFast.packedGroup 6 0xaf456080610181028e0238c5480eb002c564805f155a0b1c7c58e691386397c5408ab300362abc62a807500422af402c8ac70186036c06e8ab515820a8c138824508f20b3a010c00b1592008407380a3156204944e140a3958e002c5648229156a008406e8ac101462abc122805f155a03b438386570ece2ae43828cf501ce126c15281e704420c2407289510c5a0f8a051c021008a028a076c0e7158e002c5648229156a008406e8ac1062e126c076876d07bd03b61c7839315762afc1fb87da81cf002c50a40a38eda01a2010c00b159208a455a849b158e01bc02f8aad00b6001406082a1058e0b0c1648ab115662ae411f81eb00421664111806399ea1ae43b3402180be2ab40058ac905922ae40d482c3156601d41148ab5158e0b1c558823f00ae0a8418b802115821d9c35c86b719ea198c698847708f60c4455f8ac515520e4c435400b958e002c2cd8abd0b3a2ac42cc8063015a04941174063958e002c2cc859b157a0084560859d1562017c55681ff00ce38bc4f4402181ba1d0a005cac7001600845608c431b7a2b0c0518ab100c62abc11d8ae280c70084560800b157a121c5638c4315760fb41c483d10dd632f403180a31562037402d80050e9e2ad40738ab313fe3382073cd2b056e09ec25582de8147039c3cb806300162af42438ac700422b046218abb07da0e241e886ed01ba0164037805f155a00147348ab3055e03b4540866d062e2ad469382b91cca12ac11780a31bfe0b7a076ce6915662b1c7948f25156a0a54557824504e221b2073c00b157a121c56380211582310c55d83ed07120f4437380590bd2017c5568003000a16b40738f010c662aa46588fa91966069c55a8ab315720c5c43940e78bd2002c2d68063157a121c56380211582310c55d83ed07120f4437380dd00b2017c556805b000a2abc2c980a3063a3ea479d8ab509560c5c122878715020aa433340a3958e00845608c430ba22abc031800b157a121c55d83ed07120f443728ce901ba01bc0028ab307de07a469382b9091612ac55f82df04de04ba031c021014a2b02010c00b157a2b1c1c38ab50a7608ac561800b157a2b1c1c38ab507e2226c02f8aad08162aec05085770dce2b1438282530fb62afa005c00b00be2ab424c8ac5091a15dc560400b958e002c0108ab5047e09141248ab1155e2adc0f685ab046218d47a6402180162b1c037800501b6349c4ff8ab080172b1c037800500162ac40108ab501b6349a010c00b1562008402f8aad01462b140318ab9035203b4560847d01cd03b606e840300d5039e16685e91582186c3c387851969018e56382cd0bd201bc02f8aad058a018c1168ac10c362a041ea847d01cd028e56382cd00de04842f4805f155a016c00284890356028c55c82c5018208b406e83d51582186c073c7871969028e24486ef0ecd002e563806f0242017c556800b158a06ac0518ab901ce2ad418b80ed0ecd039e0058ac509122b1c037812100b6001406d8d2b1449028e2448ac700de017c5568005149e2ad415d8a4280172b1c037812100be2ab400580a30352069455c8a291555002e563806f0242002c55a831701ce03b602b8ac700de016c00186b90d6e33d46f282231d3a2afc0f28aaf07260114018400b958e01bc090805b000a036c6958a4315660aec6708ab90d4e1b4439680ed0622002c55440ed99c21a9c36886a30de2036c00180050d4a0dac555834106fe14bc29f8abf090629743b240e7862e0b52070c497057a290a05cc05f155a000c2bb857d0db62b12053c04500d1028623c83e91a45027e02f8aad00c312741f9401f957a2ac4152889b08ea2844564849d158a16dc00f84f71f41007e0d5827c8017000c00281330262139427e8309158a0dbc3b086a5068214bc1bf8aaa8013038c0d1400380062af405c8aab0012121c242847f15922b1455f86451e09002613e800b013e2b241218009158a03b400f80e11562000c55e80611552015415580e70032069c66b866713c2050c373831a813f006404f8ab51902278204fc003157a038455885a100122b1400580ed003e018455482ab14b2075410d400b803e03845588003157a018455482ab014e027c0968ac90b42002c55c82bb05822ad45598a591422338456086ab0dda395c1a28abf18822aea04fc0bf003e03845588009158a000c55e80611552039c04f889b062e2b0455a81b7057a0adc0948ac915661a042d080a0825b007c0708ab100c22aa415580e705920b0c55c8ab303660c4469a40a7803e03845588009158a02e4555806115520aac073853f157e01dc053812d15920b2455c81b31a4104b605380b915560024562853f157e14bc00f80e11562000c55e806115520aac2d0800b1a5a2ae42df82c11565029e05f801f00122b140308aa901ce027c44d831715822ad40db82bd056e04a45648ab30cf61bc40c3401f81c22ac40048ac500062af400284e5003e226c18b80ed15822ad405f81b7057a0adc2b38ac9156616847448ec3030d007e0308aa903aa03845588003157a04b455c801f05760b041648ab515662b2403a81eb0b422964752401f89ca029c121801f1591029e0308aa901c22ac40538309025a2ae40018abd00122b1402a82ab0cda1b5427b8ce30bda2b22053c003157a13940708ab10012029c562412d80062af40308aa909ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c35b45a98f3616a2090c79b0241090e3cd8242908b1e6c66d48438f362be240fc79b1f6d20363cd8de090171e6c6da41058f360412404c79b1a990ea63cd83a88ff71e6c69547f18f3638d216cc79b05b11fbe3cd8de28fcb1e6c6c347d78f3636223eac79b1a711f1e3cd8c5e8f871e6c61e40c18f360302018c79b00611efe2f98df28e5b3de47b2872c8e2b16c438a42698be609a23dbc6b30c5e150c71284f08f2f0d8c70b431986323e1a3c3c1ef09e115ae2c28d98897f17cc2ee83ab089e18521dec5f30c290eae2e985f30b91098e3cd842b1b46098c7c98787097e0d341de83ab1fc912fe3cd8f9302d2380c215854d0ba612fc258856b048609842e647879f2610ac1a78d728f0b260c474898c8edb1e6c7b680308c0318046f9476b8a9a35422e8c1d50b9114d62e885348ecf174c788468197d606822f7c4ed0d010d161a285ef169e2d4a3b2c141147d1d8e1058fc28ec32e1c5dd857717711d5e5198a790aee29d23a8ce1708891d3e17d8c4c8e871604478472f8b6233b2396c5b11d791c662a584e08e1f1efc51f470d8f8a05fc3e347098a5e10c2383c5e31f911bd608789ba8ddf3f347b346eb8bbe37a236dc6db0dd627342da89908dd716cc2d8898c8db7225445385af11551b5620d8c2e8ad712a4258856a8da7154c27146d18a46323a367c2310d9707b42c846b98d7205f40bd8b288d73000c0bc8aea8d6f01ec59746b58d6a2c1c0678afc8d6b031c0648bf28d632c2c0bf8b988d5f065c222837e84e309c4577421b894e3f32093c44300720fa41c480a11faa0e82006c847001a049a0f5c21b03d50b1e163822c8747132401e83a28d57155c32146a787220ec47cb84328d4b03bc05b81328bcf2fdc05f85e68d47018c24b8df28d3b02f421843ff87fe3852149c35d04ba0a4a340c5011baa370233fc07d1e6119b62ad89888cc309e425c45ef861e2e822f6cbb304762f42176c2ed10f607e40fd88ba8bd7088c3ea80ff0fdd179e07184bc8ba3143c40645c18c3a11bc06a84688b53178c2d44535904214644c3446988de3bf4234418182a606042bc85348b7707140b845b9828627ca2dbc7c3103e217c07c88f68b5337fc7c145a78b4e211407d80f911e9169e40e87d701fe1fc22c9c62d0aeb189c4bb42ad85620ab45e4455d986208d41638f9687df05cc2a3436d86da0fba243c02b090d144e23f89f487a3038c1e8450188f21c320d1c5e503450a0e14185e681c301fc070400b81c6002a27fc13f1e9513f62738f4889ef05e479b44f18ba63bfa25cc54b0a81129e2ea858e82eb07040ba44a581ae3f4a244c5d31669121e00c88d885db0bb435a4483827e30e223ec38f09c1085e109821703de35b2069c0d31bb111d61fe8d668897034c77b41d58a7e0752223c113022e01447094425835a3ee2211c53f18d1103e1f689ec88173d442a043f38bbe3f221f7c4450bca3a3a1edc5db1fa10f6620c8d59082d0f5e1b28fe687ab0e747bc8b150e1d0f4e2d9821f17cd0f462488db885a308dc16843c387623afa1c3cc8916ed053608f814c870b08cc162835086872f241a18bce86df107438c85c086db175c747436b88f212921a4c039073e198404442418426085c2ef8d148473090411c4345973e2ec41888b50864f13d465143238c1e190a18ec1491ab90c6e27a8eb4862f03e407e884a82e705b40b981c50a8109ce040827315ed0c3600d802b02290b8607f828685bf122c21842d5890238da15fc04f0096067a15ccd4718660d42159c3990b5e216422542ab81e205ba024c0491f0109f60248096829b03e4197814d09e22d1a13bc6410609090640582410ff508e640587fb04722932134c5d71d81094e0158019042909263158564848f15446be42258ba6321c7a1410b82160892121c5f71b0108ae1b0830484530d940cd422786c23822112c2091eed088e11180fb01fa210a111c85b01f223ca110c48b08a610d2010c02116022bcc1388afa8437143c28a89a683ff06e466441eb903a141c41041d5838a129a0dbc5df0bca12e20d9ca1b0d61068e2a68de8830f0ebc573412d86c637d2094c673020504967918f9a824317541318f8281db14ac26e40e783e638f2072cc431a7a187205cc62b013f18944bb4075839615b2031c5d904ba173a030c11111ba3dda02fc42b1b45016e06b8094807f0d7c6d9402180422fbc13a8bae804309dc1398ba8803f070c5d6400b857a184417040098c6a04c2002c38f07b9000e4f0805f0006018455a400380be00242cc8021157a002c5648ac700de016c0018005003e2b042488c4301822aec16382c305920fb41c48ab115662ae46de823f19c22b0c355803f0dda2aa46bf83d2803f017c0058ac9158e01bc02d8005003e0b1c04f80c080bf00240058ac900be169c558405f80422af456380dd15820fc423c80db156a030c05780ad00121664037805f155a0acc15280628013008455e8ac700de017c55680751562167c00480ad015e030c06d80dd05662ad456082a508f20fc4031c0b916e63e82004cac700ea002c564806f00be2ab402d8005003e002455a401f956200840058ac9158e01bc02d8005047e018c0608491003e2b02031cac7047e008455e859f00162b2402f8aad05860b245598ab900c63382030c00b15922b1c037805f155a016c00280098012) (q (ReplayFast.packedGroup 6 0xc0c31f864103e625cc0768253042a13844c289650702212c29481eb07350e061c08e0b07de14ac265843289c3094c0ee85f304d21edc37f856302da202446e852903d61ecc42940ed8602190407684e085bf0b7c2bd458d91462274440883905e6221216fc33d06060b7c270c52903d626141cdc58d16750b7e19e86410c7e22dc4b982df130a03b4127839b0a5614d436d8c1c87371aa43c385fd087103b627083b501d90b7e45b85f305be381c3c3852b073624f436d80a713e21a8462083aa8f0f28542568ceb0c310b7e3c382de916f2e9c10a481d86f222da3c2c6eb12e51de64d3881c8eef006c04a458d90a6201407d8952870307ac2c642c985920e022c5c3cd0b15175e2eb87848e7328044d2458d93ae163439c89530e2232344ac47758eee1dd45658778861b0c3436044c392ca2014486896b128a254c492895d073a160417584c30a2a36a2001cad7162e000a4ebc945073a254a2c6c58d1c7a16044eb49e38b02130473548bd965627ca042c1dd1186214c486894512b2286404288bc904f191425c469d93ee120c4f1424f9186214c486894512b224944ae824f12dd13be0f18df688d327044db882709de246a1dbc3b70e310b0664982c106f600bc34e43c598de28c20f1c3ad0211050660e834703c607745c08141173605ec3e64029805201fc0548d9d08d212b41e24381999e0e042a1442f806210bc6b942df8ba617cc16f861919aa13c2244c5670d650b7e16f848885930b2416085ca9137152c087889a8d831b0450882aa83870d5c0e182aa943320140e98852942b177425683af1edd284605d8267038525366e3894d038e0d4a505cdef07070d441c181c386a2070c1ab49ad874e042244fca0b1059194e3298a068e7b391459586148737385444f802f091101464c580508637371c18d8ef48297259c1cd8954828b1cf43404141828205140a58b4c8e7b0264055837e8b4702fc7ba458b8b02168c39e858a93333f7c14b45d7933228444d642c38bae368c16185c894230e5c1cd899e93330e641cd8998861f150c2a4863d061e3e3c728414196ce050460e4a0f8486172a505c921023e26fa44fc3df1d2a385405f889e8913174c24485c894030e744d847658eca29ea0a0c141173523fe69d86a086232d6c5ff831117ad1e5e3e18d1f0c7a2e9a0c5c44511fe062c3cb49ff89ae37da4fec531153527d64fe89f507f20fec54349f39d923b4c767470d8e1a1d624f1ca0913e605fc4f149fd93ea2a2c1fa8a9e93f700b41e242b3810a0aca4faca89153a0fdc55149c38aa615541df46538ca6287a410c7e71386220229ac8210a6927c670989f110422a8a4f8c7450a6a19b42b28c2c93db27b42ce859f182127b65e9859b17bd27ae5f28be307d22fa2404cf0f0b950c6618c880885870b0c13249e994be29b452549e78c8e18da028c05107890c3e2278f7a8617279c1858c0116b90c2e187830b16c5279e5ac8be08ecb1d9450f498b805a007408a466d8cda262a002c4990009208628c850d10410c1e73f80a7060d27861dd84b491e323c453d49c3823e22724d3c9a7023e24524dac897083a228a2b5ce1d09820bac2b541e385fe0c0402781e2935730445ef859f18451bd637a83910a8d212e70589c30e311eb62ef807d0f5909de13b84e28407080c11546f593563bd22f5c6f50bd51ed60fd874a8deb1bd43da83ad02091ff61ad884b18e6386c360820f068d0c5e66c83170ff9206e6598fa91e5517ae4da810f1b89088e2f582231035277e2948c1c939b04d409b8e2d1f0e00ac05d8ea291d314ac60e44879cde178c68f8dff11d10596012816485a300b424342a5854a0b4232ac0570ca9048603e812084e70b3413949c78baa2cc249cc5d91271207e7f0881e820b04146d843c780a20f1a4e1c3af0a5526d61b189b49097081c42542e5851a0b920e6c1dd039926460898031074e13823cdc4b30f3526360b485468feb0b6413d87f482cb0d741a8835304ae059406049898bbe01bc16c880d0c2d261e0b280f492f30ea475f48f782d61b02205c40b0b591fde19e8e1a8fd71fac3fb48f585fe0c0412989fc91e70e744a345e58bca355a478cb5514e9222e626882390462a82441c6151e1a16b213ec3651d75035606a827c906720cc44181531115236664d88d891df0eec7f4455f8abe150225dc0ad017e12ea474c109044d1d466518750889317d4748422f845e270c22448d9989e384245dc4b1095203023cdc06f0f350856017801d0429228626e840709c1227e79a85cc91370fbc0788546912b02ac4e348938ba617c430a487f876e106402184de876712ac25980c081230ecc048846a86e718fc30b437186e20dcc060480999463c82088c86d10110426088810890e715b40e2854690db2b4c26e486b8c7a185a084c10900611d4607787b2868f03c408a424f85d6093c1a347458c4624f22e8c5f30ba618b435985d106a514de2ad84c519310d1e20e84c502a60d1c29b473387e6154c1af8750829b074c287814c85e7054c17945c38e661d142e144479f7a111a42fc24f1bd517be6078b0b1842306c5b085ef180d216e5058a2c90b3216442d843f087a2c0a42dcc0308862c1242ccb071826110460246818d02067a1a5c34b0971212e1868304908f05bc15582531eed1e6e2ef82d90c3919fe3cd867e8d6f) (ReplayFast.packedGroup 6 0x1f1411f813b141912ee29a852b14ed12165e9848517b5112622488b08007000c39583e90d722dd435c8adb163512e67348c3706a112be0dc8d0488a318a40c784508827174c209447d916616c44ed446981fe2262228c6291351112648283331059111e472847c876f04341db405b83fa16bc2c5404b8096016a216c0bb017a1832209c2430c290ba62a7816105d110463a781b2811f12bc04743d38932126c32643cd879a2d240da8b7e879b06b40d88b5e878f10ac3ca43ad809e237a1cdc4dd10da3ebc26d42f38a1e0bca131cfe104c50d6e19687b4861b211c0b842e985d21db2185c54b088e382a010c01700410bf603186a308610bae216827885d301ec03f854485bf152c0b586f4858317542e784491f2d0afe26082e880bb072402e429b8922351a141c5f31f2d086e320829e841f071406041c385720b6430d41a38472320411e418f92ee013e317804e83033b5c2098744828b0afc340804b028900860588020828326dc4e089d10a66267a010c07d015202cc05a8e8118aa01bc03c802102aa1e0209cc0bd0865042e6618d3d053503b60558902813b12ec5fb404f8c5a013a042ce151d2a1732030c04319ed013e076804f0f4218ac03089730bbe0274076804f103a021436d84cb0f362622042c1a300c2013c2a586eb013a0cf4315898503ba080450c8b9880c30274076835b0216021404e80ed009e20741ad88c100c2094c787862b02720d443248fc1048e12e47ab820108a2115c22e8fa31db20bec4c28bf10bdd042e19e88f4810b03b4027881d013a0bf412981390dfe021204ec09d0bb625ca04ec0ed009e0bf41ad820b013a3f0419e87fc813b03b4027835b0ed603b41ad804f05fa042c10785d51f8218ac105881b013a25cc2f985d11e820d3c7d187f705f614a40f5898503ba2f645cb8b09183e302c5be817b0b42213a085c3510c8e3e5a027c0ed06b6013c58681f30282060408589731192177c1f9818f04f62efc19e89cd0a5207ac4c28c151c362d7410d80f7102a20ac2688778831f013c0c0897307e6177c37580ed11920d6c58681410f620d5c0c7829b0fea18ac26581c28437267c4e0841d13a1070e36d89c30c1214942eb8c28821703b408586011be6279c377418181da013c4b984450ba60b020a0c0ed06b6013c586820b12e6176c1608444809f0bac076821b12e60d6c123818103860b7c460804f05f60a0c13d888f06b6070c7d4852903d626145fa8bd9161208fc0a0418183020b7e076897306b6086c12382eb061a25cc16f821a834726140d143078b862b8210dc62b04350bf646080ec85d71fdc07642ab89662032142c94512de10744ae421b81da0d6c3d8833d18e6386c17f81c305d6086c1058257050a09ec4c2861d05560d4c1bc83b30db60c2a155c0ed067a386c7c882ab016e145c1cd421b81da0cf4639835b1c36070c0f7804f1e1e1b042ed85f31e82086c620861485d703b419e8e1b1f2231cc175820b0402261444f8b6085d703b419e8c731c360d6c0e1804f1e1e07bc36082eb0baa1ec410d89ad0d550bae0f7804f0f6213bc10d42bf857e252a082c6050c060302076c0ed05d604142a78784820b18ac076833d0bd6041431684f085cb012c17242eb8c5603b44b98a1d020a0cf417584c2820b03b419e897305d60d8c3cf8105005e00b44bc89270a5a0c1c4c2833d14ed0bae1f985ea834707ac27040ed8c5a03b20a9c3c712fe0c12076c62b121a03b41e683d3111e0bac0d182fd02a60eb449242fd81da0f341e983611c1203dc17e42eb83020bac498892d126624bc49589290982141c38a43d381da25cc375854b07a50bfe79282fe879b03b420884bf08d209a429b8925121a0bae17589650ad6254c2bd83cd073a20a42c085b1116a16222bdc95313ae25ac1758581116a36a22b5c8ab113a226424489e3112d14de1058f4288d310444ab84688a0b14dc48a4469926a03b425f841108d224840d182eb136227544ec89bf0e721d0a25fc41101da12fc234850502a514de28389168a0b24d44698869124226fc4e4855b193216044ec44bf882203b437584bf0aad138619e89de88d3082c791441181da17641b08fc101da0f4e0c08153124a24341d6c85312ba25ac4ac85810a6d0c2e19e853511d106061b0820b161903b60c084f1030203b407b897307a60bf6486896b12b224944a9856b12dd093e2ea86ce8303060419e80ed11363e440ee8973049e25944c288c30616091c17e839b03f228645c3439b930a07743cc882116950c2e7c88fc5010b0214402424f83ba3e442a585db16de0bf473c8e050b2a27fc29a8e7f1f8a0eb40d9883f09c21edc324830b0fd627ba0c0c39b09e20e6c4b980ed01ee093c1e1860912ba254c64f870b0e261c7c349885303022492127c24f12e50e6e4b9833d01da093c12382fd0bba26141cd83af095a28543548cc311c63e8c30c84111f1614144e9857a82a711a44e0892f02a621822bdc58d0fcd13c64a9888f12ca230c486896b12b22494175858110c62c42270cfa909e1122644e850711310fbe07184b687a717cc7cb84fb1c823d0a1e6c50713350e6e49e8fcb0e7a223c486896b12b20e061e683d285bf1774160c5f30ece18546928d1d01c636b4244424f849e174c2f984f10b920b0435984951ee6159c01780bb04c903b616f833d0602))) (q (ReplayFast.packedGroup 6 0x176c24b8fc11c1a3aac04183531c860b9414c807f01ea16a416c81cd037603bc08589e510a903d602981110bb63d7424b8433112639947e08eab057a3afc14c82db1936347406d811b0056322409980f50ea621544b688070eca074c0d983ff0f0504ce0778301063e0cf43138136823701fc3e1811b00130024099411b8236060a0c4c63912ed060e09586350c522422095c337024b04f440341118bb6014c30a40838a7e14e409285db00a61bf45b7828b198a125414c85750ad901961ac836680a70a6437c80650966176c0c18e79094e101c2048f2300a6122c7488083053201fc088812b005607bc10382051f2e283c04c85f70c22057408d818903720704160418982ba01fc0e68d490a662242095c3fd1de212cc203805309163a4403f884305d212940c484fb076608446a4812b12aa201c4ad88550a161d42108c50301ea18dc3a6863a8313059c1084111996207b4589855c80cb176c0c184a71e46122c7488083078213442a58ef500ca07b40888f2d0c5218d4295406580ca18a414c897680cb176c0c184a70722122c7918e910782020c0328ef1096e038c06e854b189e0a64143863716de3bd4716818909ae18e409e85170fd1062677a854b0222081c77a8e0b03120c2a143c2990ae90a0628b813d0fb9020e0418299028e25da041c08300fe084627d83b28107122c2538e910a7e3c8c02981f30f760e5414c80bb037e15844dc8409080e39e410880830be22dbc72e86f90c6e18ec17b828705010b061608117004a1c343f442c1822e00943ec428792b6141c4aa428186560a040cb80f712aa0a1c4704281822e16dc5014211894e3c8c02985db0c22184c2e58281190a3d6479082108533176c14c86b30be6125425386150c2e3a442b1881e854b0ce425d42998bb63d7421986fb092e193213bc05900ee11fc333425388a22612115c0b7198218d435240278c52009a0f3c1e7054a08dc7ec413183a6213a013c0270a4201ac03480ab003204c2113cd4f159907660e988508343271448c821f114505160a18a3e825b3a5414c8614822b28d41f68a36815302b4055837a80df0fa41b54027826a04dc00c89f8804b3134012848302922822012c5b913ed000e19e8625000500867d48383058a3caa001c003004a258417d8021016602a468987af05c5009600180b10f6202cc1bd8025026a005c0348027046201bc05481d9025a000c3d880270462005c034811505f6051426a87910041051617d8003016602a40a282e30041051600187b1004e08c400b8069022a0be41238b23016a02a425b822b0f1e1dec3d387a90f260bcc3bf4115815202c40ec80b306f6009409a806f002e0454096c6530ee9000e11382c100060bdc17d81a10e4604b41f985530c3e094c38c8733028904b629382c100060bdc0d08723044e0efc09641a1867a18e400182fb014e0bdc19e82c1044e09dc18682470822188c0ee81a1095d0c362368623026a077425f880684ef000c096c0a706c5000e001812d0006104419e82771cfe330c0358efb194e3ddc05580dd01b21c640b88623070109de19e863903ba000c19e8227061a09dc1a58d6b095f3eac09a8c4d09c10d2e208833d0c4606860d08806861b09940ee8003067a0b0411382f9048e26e41b184d91ac61bac70b86130462188c0aa8d190f320d2c18686c11066288a1b1c265165627cc2084265882208ae4fa89430d410686288895a80071044160822700060d8c39184cb095d000e20881a11eee08ac2618cc300d63bec0348ca7015a02ac06d80dd01b2006c00c823304ca05b400188170a4e2bc44f5883b105e087c41e44c38342104419e822703ba149c261846d026a12fc270c623100d130e29384c2895f149c1df84c2845708ac0d0c411044e39fc028898b07c2149c4f9419f834212bc0cf44cb86c639fc182446d803227ea208c745127d0e06001885485833d6c19e422788da13c465382270bb60b041b18eab0e461d8c32185650aa6149c4a48c8b102e164409a884305f60e0427d8f410bea236420888228703154c64584cb15da26e435782c39a52313a160c33d0c720cf411385db1f9613c44a1846d0b220bdc103820b05f6190c270814709f60b041c08c9508aa0b0a1c0c4fb0bb63f2c4a18ca7129a077425f838108be1a844074381994e077425f89431ce6203c3508f8d0fd21c341c087ca8583082c65383bb1c1639cc0ee82c11c8225342778f8d0d4219b4502880e89df077427785091116146428687e28a13077438683c50f9913be0ee853489c3176c32185910416132c528845f09de322c2708557137205b468c854889df082c3cb8e0b09dd089e19e86390a12089c284852506c613c44a18ca708da26543508aed096a1a7c6948e4e8a13149434284f108da0bec3b18feb1e46329c4a18445127e1a842848aed0a6d149619e86390a4914d629a88350fbe1e6434e45358e1a0f143e745338e1a2152292c46d09e214cc29289430a6a24fa29bc2dd129208c413589e915e221ba29ac50910aa201c4b6895512b603ec5a045259286329c1dd84b50a4914ce27882f90a6627846fb85e11d6514ce23684f11286329c292c6a1132913c62368ebf12e913be4dc813701ea05c4270ca0b09a302b46c844cb91b629ac70844c3917a27d225fc81718990e063e983810fa10f161e286530eb2) (q (ReplayFast.packedGroup 6 0x814599803700de019c0238bd109be1e22093cbd317b20814599803707ce049c1808bd109921ee45ed84e709fa1ba438e851a824f2f641028b3317ae00440be8b79024e14fc24a8c7082cf15cc5ec412987223b8462441278ae22f6a008cbd7019208145998035006e07345ec812717a20fd42648c9d02ce19740088128824f01bc09341cd97ae0814599803514a607341248bd3011632e45e8408b88f2022a124c0c9040a2ccc01a8037080a13cc27c8bdb16ae0c8c074867b0cb619c464e808902062f4421d84c7008e35920e6ca5317ae03241028b33006a02041938bd3080a31ac5ea843f0112196436b824918a60732124c40518d62f545eb803717a211ac785852f04922f6c2ad881284930924715432797ae0814599803508f208345e8808b88860fa40454323840a2ccc01b84e509f23f6c5ab41b5889a0c7a036c06f00d901c60388205166600dc03780e9036a335c63682a10cf61adc32d8edf1719075e1028b3302fe031401b8b57034e0c8c21d8edf0cbe1a6c0eb432396ae0c9c339830b040a2ccc074817f006e310c5e88d5d17b210340378d6706450c9e1858205166601bc32e8edf087611045e8840908ea0c8e56f8eae86170814599806f1bfa19ec32d8edf087611045e8840915be15e45ed42cd840a2ccc229830b15ea197432f865b00e2031433e869b06462de41668ea10e822d5c2728dfc864703141028b3302fe00dc0d281d6859b081459982cd038a14fc4a084e509ea37f45ab42cd97a601641028b33006e01bc5ed848503560b343328c6d05422d5c0e08844863f122c0378a53081a12da186c205166605e4075803717b23574529830117a10c2e1028b330876114c76f8af4857701bc422848b040a2ccc3468d5306162f2c3fd82bb06850c2e0d2803705d10c061c8804708123b8a175c2eb14a50bce2978c4085d708145ab8b3301d600dc6218bd11aba19bc33c8b9d084a2f4c272874085d3032c0eb42e389fa26746ae42cd89ca13b46518b56858f101403542c5880a35ea160c3f917b90a666218bd082471b8c33c83cf0022048a143c57d0ae22e345ed849918b508160378cdd14a507fe57a8e8714a506ee6218a52806f00dc52940c3837601bc0f04037806e2f5c6de80c3171a07fc6848b3283ff2f640618b8d027e19a45ab4037806e294a0c1c041030500de661806f006e2f44093c0a314a5022e064897d011100de037803707ce01ac529403794a62bd422180390306005c00c804500862e7c5998bdd0b0e03440938bcb047a022c01b865d00263b1a093c4430072049c0ff8bd30dba10141d284c917b107fe0618b8d0cba32740ecc17702fa07fc5bc4127888600e40618b8d07960e2409383a113da1b6440586e317b6140427684e51e8a2d5a061c06f14a6030c5ab813b19ba2cca0c1c06f18a9059e22183488187294c03780c3166605240b38bd882f701bc0b3cd9f1a2e2f6c068840d02b715dc5eb40d180de01aa061ca530e7e01be529806f17b205ec5eb80d9014315f45c6406f83b205ec5eb80c3040a2f4c02c847901a22bd452980d9171a08345e884430072060c5e78bdd00de1c1438186e70de2196c28080a102ce13944f6852f02b5060e06c8b8d01b62f2c038818302f62f5c06182a703521c02106ccb914a5059e06180ab1dbe02242898166840b08140ec817b09e6060c166820d04231014529420d9c5224ec2d2861a83b305ec5eb8bdb0aee0762102cbcb01b6294a068c0d114a507665c680d914a5060e0bd8bd703062f641fd8bdc82cf2ccc0b38bd4830705ec5eb818317ba0fdc5298bd101b207366ed81b3971a06262bb8bda83070f9c0bd8bd714a62f4c1f48ca717a105ee06e8a5282cf05dc0bd8b7901e23bba0b1c34f179104ce5bc832716ad04c636582c682572da467e4125878e111207cc83710ee03e43f0412183b2200a08dc1311001044647f89f48217212407f891481eb14fc7b940e18036369a06fc52f0ac9021629689271675020e438808311f6247c45c4083914e23ec46540538c46013a004c07f0bb6014c7ae8009086e10c405780bd082500260298e110bb63d7414c80831e0a14f47a180090c6632c404285f119be2e946888f7f024102162198497081500267a180830a7a0a6478285db1eba01fc042816102c605743e18e4301be34942198d0d0b96326c52183231d0a002437c812a81bf08341028030810b3d0c041853d0bb602141458642810b02147a180830a7a037c68e85db1eba038464a80f481c3176c7ae810b1b9605b408e80e08217129c07acd25086503866448e430bb63d7414c8d2508661a9c686832301c2326c17b812481bf3d0c73280830a7a0a6478285db1eba014c03f8f7f02d21f0c13c82eb1a1a290c64d800901be03be19b8629067d037e194875710fa2382042cf43010614f414c8f050bb63d74029807f11ba037c7bf87c300623afc73c827903de1a3c04280ef09ba24fc47080f5031223c207ac45110f903be26b86a1127d037e7a180830a7a0a64782805300fe176c0778db70dfa125c3068ebf1cf234ec62585db0dfa0a2c72188dd01ea10bc1748fbd02ce03cc1b380c105ee037c09240f59896176c37e828b040e326c68e83671d0a25dc76e86270c5218e4716813d127e23c443e87f281df020c29e8b6e8107176c2c880ef0c82020c2a140ef8222) (ReplayFast.packedGroup 6 0xa3c5ee809b0db21b8c2078bd30806312c3e08b9f0b2e138c0ac409b801a2f541c582051666132401e83a3073e161c21d82e5173d003e0068bd500ee06a415a8a530716081459984c9007a00dc33386651bca19cc36e8ce90d2a0e7c21d844115ea01046e78b6d02ee09bc1748d5d1796003c726812f1791025e52982051666004c5ec809717a213245ed800d17aa00dc037809b17be31743f28af500f6110457480eb16f1026e1028b33012e2f4401e8bdb039601bc036848f0fe22f2400981cf001a2f54157809b0fae01ec03c8b79032e26bc57a877108821da204dcbc9055e00345ea85bf0bd208145998bd917a213245ee83f901362f4c201893b10d6138c56889808137103c2cd8888812f06ec036c01317b215f45eb405d87ce3a1a009c05d17b6004c5e9820d01362f4202ecbdb14a6017404b806c81430814599817f0021017604b805d013303140ff405d8252123c0068bd500262f4c23f838d012e02645e880a10d2e0814599805900ee00dc03781270cca0a8402e8079018207146798b7880bb01bc04c8129091e2f440068bd500262f4c23f838d012e0284529805900ee049c33282a100ba075c57a4129801a2f540098bd308fe0e3404b809917a202843818bd7019a1f6a093c1a5034e04ca07ace8715e90286378800d17aa01bc07a8bd7091e12dc21d80a1083d03d63788f0b014314bc3a285648133004c5e9800d17aa081459984e509ea3ce40948b56812f03cc2bf8bd6802708447158625002501ce4398564802713cc295400d801a2bd40508b8d040a2ccc0bf801100260c7c1668a52801b164c0068bd3012e004a023c0370ee500360508b8d0132114c5eb843b008e2f440068b7900e606940ae8165024e03d403f806f054203040e58bcf056a0ab41538bdf1796171c13f877704cd059610280a1171a00345bc81a500e6049c07a809908a62f5c22d843b008e2f4403f806f1ca6066c1af815d054203040e58bcf056a0ab45ef85c7186905761f4847900b20334380400d8132117422d8b2d01ea01bc03f8127038a0304150853f0132114c5eb804717a20fa423c80a1171a033401b8f331e8e16ec5ab8019034e003404a84e502ca0ddc2b741278132114c5eb80a1036503d604c845317ae02840938b8c813302845c680f517ae0264093c4950311026607a8bd701422e340238bd10026081459981270132139427984f517a62d5c23c83e91b0604a663b8dfc8133004c04c8a5316da09bc6e78177008203d45eb847900b2049c0508b8d019a081459981d516f208a403980eb034a153c2b3843503962f3c6658bc90b8e39345ef8bcb056a1aea093c0a1171a03d40c48bd6820b05ec5ab40f5863e004a079c40d14a5034629784388143294c050818315e9028600982051666294c6de81d90021026e1f68bdc81332f4c04bc21118d501c677384ed0d061bb46c1404780260814599804715ea01c4008817f171a024e6298a5280e306d4009404794a601340378c51002708140238af514a6010404d801317a2116420081288027025c0bb809b0726124c529801316f201c45ed81b1040a2ccc075804715ea2f6401b8d5d0cde19e434484ff02ae2d5c297843108a62f5c2be8092812f011c57a8a53008201c45ed8bd900de025c22980988137011c57a8a53008201c45ed8bd9040a2ccc0378bd309ce026c04b843b08a611645eb8bd10a023f54797409b80e22f6c5ec8bd314a60814599801316f203ac01b817705c62f4418080998ae22f5a049ccab171901c604c804715ea01c4049820516662f6422c8bd1099200f42298bd707ea10ec0098b7901d600dc04d8b9f0142357433b86e117ba161c1d240a1840a2ccc0378179188e2e3204dc099008e2bd4038845b052101c60238af5013211645e8845d00de026c04a817700e206445c64099808e2bd404c8b6d14a502660238af50132026e0208a528133026c5e88495040a2ccc0098b7901d6011c57a8bd9006e01bc04b81771aba19bc3448071171a064c04c843505a214bc0ab81ad035e2d5c5e78325033101c61028b3317b2004c5bc80eb006e3574339857d17ae01c40e482ea8137011c57a806f1cc61eec7cc8dd901330d944bd4013808e2bd403f806f01362f6c24a853f038a030400981771e8e05c400c802d012a108c6f887e504b1004e04c8bd717b2011c57a809b17b6125429f8e9317a20fd41028b33099200f40e2806f00fe030401b80d116ae03a46ae866f0cee1ab437186e11e7e2f4c6248a3b08760e7c00980f30b76061405040f38b7a0a841a0826104aa2f22068c09b17b6071429f849500fe01bc07981751b4a0dc45e0409b81322f5c2b88bd8813303d4037804715ea0264229809b02ba373c529409b81ea14f4037804715ea114c24580d1012e026c00c801d02da10cc1ae897a81a301bc0238af501322f6c0688bd881eb01bc0238af501322f6c5ec8f1901a306142b98b8c8133114c03f853f038a03d4110802d003a0dfc04c8df3020a33e2023c047171a059c5ed80d116f23c1431681d481a3011c5c6816717b60814599817f00222f6417581c900e219cc18640718d320aea023ca53008e01c4064c40301a101c6023806717a2124c5ec820516662f5c008844302ee05f45bc8c5916ae01c45ed853f18e101c6064847b09d201c2033c06f14b5011e5e9812717b2)))) (q (q (ReplayFast.packedGroup 6 0xd404480c7011a193c5e5826f03ca09344768bc8802b001c5c681b907ce181c0b7401397a600345ea8b570002002c33d86f10a2614bc32d868b00260054020403b893a192c6194015800e2e340df806f0cfe2f241028b3301d205dc00a8b791b1a3c6c5e7401582ee001c5c68205166601ec0c2880b15ea2f2c01a80c70111004e5e9800d17aa0e3423f8b570002003c005867b0de210842de86710cb63ce41f38a53040a2ccc0748059000e2e3403b803700de39c46a28b9f0076193c0f2801516f201040bb81011a3607d41a0808d04d6004c57a4041800e2e340df806f03bd005602c800d17aa01dc1028b3301d20e3401d864f000e2e340df806f03be0814599803b0ce2196c0038b8d006e05dc0c2810115ea07d4046400b801a2f545e98b570002003c79c83e7071a11fc5298205166603a402c8077006e01bc65f8ee7084a21741848bdb16f22f3c6a28b9f0076002c21086f30ca207a47128bc880270a240c8400b80de01ec3f2800d0015003e1028b3301d200345ea838d08fe00dc03786e50dd21bc463a8421197e3b9c212885d06122f6c5bc8bcf00f61f94005ca671ce100065ab800d17aa2f4c21d800117ae002c5e8844115ea294c1028b3301d200345ea847f000e2e3401b80411b9e112c630817716f22f640d683eb09d63574091866e80172d5c00081bb17ad000621d8205166603a40068bd517a60e3402c8007171a01dc01b806f087e10f457a8bd1009a034c731844b02ee2de40d6800b019e294c5e58c5304fe0a345ec8bc9173e13ac00081e90029002e0d68205166603a45e98007171a00345ea800b0cf619f4345827702ae0a842988bdb037e1fbc24e8bdf05520abc5e5827f1791002e0d6820516662f4c0038b8d006e31b4275809317b1001e003815b00aa03cc02a81bb17a2001c0068bd5040a2ccc02e800b001e2bd42208edf0cba196c2ad867d00da37f45e98b5714a6123419181c10589003e02a8f1314a5002e02e804700aa002c0068bd503762f441c582051666001c24081ab00f22bd40078bd3013209dc03686e70de2107c1cb8f390026294a007c00d17aa12040378071064619ec378800e80f30e2c2208edf0e6a107a038cd69003a00b424680711ace118c321818d02e637e404a407188ca06dc707406d801600345ea8007090206ac03b80590132199202ec00d17aa06ec5e8838b000e08145998b790a6213dc34886f705aa11040ff404780aa002c0068bd5040a2ccc0038481035601dc0378047096a12f421d848d17a6016404c86650cb63b7c5298f1315e9011e02e8a5301ea002c0dd8bd1001a2f540038481035601dc1028b33018a05fc2208047024d01760dd820514a626ec0dd8bd1001a2f5401b805d09523a1c57a8441102101760dd800d00de12dc2ee85551d0e11c202ac167000d003e480841e8017001c037800b09ca294c0078013164e2f4a009c00709ce13b40828bd8801f100c2068bd309ce2f62005ca53000e002c20681668017003c5ab80070ab200341028b33002603ac5bc81c1001605d44b88dca8027003c5ab8013179601545e482af07a22f7a02ac00f16ae004c5e582a103762f44003800d17aa0814599803700fa0f445ef82b5179e071c3aa8bd300aa0b8c5ec8f1315ea11045ee8edf1baa103a02ac205166605dc0bf8ce515e9004e03782a705460aa45e78bc917be01f46aa400f801a2f540dd8bd1000e294c1858af51d0e081459980e9001a2f54240803707ce100c0388bd2801701ec03782a1018212445ef82b5055e058c5e7400794a62f6c009800d17aa001c23f8bd308ee2f5c0058bd9040a2ccc2018c4317a213240078d770c4a137c4c1400f840a2ccc5ec84c9001a2f5401b8b5701d23a1c0948af480172f645298c4305822f42003c00714a6002c050805d15e9002e529829900262f64160800794a6003c5ef8097179e004c5ec8bdb001a2f541028b3300de01e4003800b054e0ab45e5867f1a7a07145cf8b7901d605e40368c4317ba2f442c3838b063a0e8c3708676800f004c5ec8bdb001a2f541028b3300aa001c02c8b5717a6021c5eb80a115ea04bc5e884c9087a040a043c05917a601545ab8bd9040a2ccc6e1840317a2137c26487a480f32f6c24e801317b208145998037019a03140658bd715ea2f2c0208611051e2f746d78c43173e165c7438bd11cb2161c0c384c91031002e5ed800f17be127404b8bcf0352004c5ec800d17aa01dc1028b3300de199433586630cb6195c34a800b15ea01e4020808702ee05e404a8b7904de071406082bd05a62f2a043c1a9001a2f5403b86650cb6198c34a800b15ea199c36e803705d215f45e58bd707a210245ee809b17a1002e0d48205166600dc0bf80a1010e0ba4137800b1795003e0078bd102662bd40dd80a08267294c0078bd100262f645ed806f0afa2f5c24784611ae104be2008e86801f004c5ec800d17aa08145998037072a1324529800f00aa001c02c8b5717a604a457a805d020610ec21e8dcf17ae1b4c20187a4820700345ea838b040a2ccc01e8037073e1b6436f86d70cea107c081852f02ee05e47a98b7882531104574400f801a2f5403b8097179e06a415a8a53040a2ccc007805d15ea031422081279fae1992007c01317b2025c5e78a53040a2ccc264839517b6003c06680c501962f5c57a8bcb0082) (q (ReplayFast.packedGroup 6 0x223a0a2c8d7043e21e20a0c88f12d6087c486404b9fc2012a099c5e31fc609746df85a91c19022e1ae85571fcd004e316862f011618ac01880530026285c09640138026011c099862f00a6022c0a0821f0002188c19c41418c462432097c0470625004e009862f1d7e0e54315803100a604ba099c62b0c4625aa097c62300f104b6029862306721224096800080f325ac44e8881113222bc03c8878825b25ac10f8504825716141b7408b8bb61b2c315822e806318ac73c85db1a3e1644096803100b318ac311896b0c5e18b402989a906723c9400580010c8a03d407940319cf218ac2ed8d1f025a164402c858f11de188c009862f12d6014c5918fc1011600c40f689a9067220fc413800a81170b7c04540138c5a014c31785f30c460ce4141862b186226a473e8fa30025031e06386548253031c1674127827a2012092c629031d028679280a08247259c4798954808f011c198812300a6201a091c0410fda264c311832d066611443fc41158c462572085c71b1009041e793816e820b2bdc13982751755040e081806b01b62fe40578e87161601a4053801d177a0f7c2cc81e70b560002081c06b01b2037460d8e871616303c73f8ca7167a301c35880388203040441c40ff913a20e444c80ff1a0238744838b3f0e250406234887881fb25ac48d888111ae241c0fd812b019d03d64b581a10ab603d207ccacf05e903d648b88f901322272079cc210b3e3032075c053142d034e247820e819f16c47be40cd9482050c51040cb9a3e0bf2064c53904f1031e3ce86230f4501360a5893e8083011c1978041009a188c43d40c59a2a0a7a061c05312e903064d4833912d6216444b88e70132244a05ac1dd067e286451940a99546051450f40a19f523ca414b409f8932319204dc29f008a085a04cc21f065a000204bc44707b9025601581070d8100f6198803c8127024c04a8b8b048a2e3a04ac23b046e2e4a049cb85170608fc5c4408d85ae17fc30b408b85a20d9a044c58106b607ec2d88b6a810f0bfc000408581f203ec07e883080f3130464685850e22213203bc623112101d60ee879900e3045451f406f88a221d2036c5d3077900e601c808a80cf32941f980030bd5019619a86270005017e13d86170536187202ec37d0b460d7415c8aff00b9013e18b88408023148c033895d0a4625dc008852300be013c46f851d12b2214c0a68064802301b473c873307e60edc037862f0a460c6c027833b04a6084c03880ad015200441a2890c80e33154523406f80da0fcc73c8523009e020a036c52312e5019e291897300da1aa420d805f0a3a148c0338959134625a2036c06d00de019e291806680df148c03783ad0a4625da037c52312ee017c197852f0a3a148c03789bd0ab625a40a6871710ca1afc3908e7907e61d2c0a081fd11a101be02f851d0a4639e4315896b00de13144ac406f8be6174c03789b70e5e2272037c9690e2e1c8436a85c880db147429189590a4601b40c788de80db01b42de852f0a460a144298c2f07e639e4399872511862594492874910bd01b602f8523029a019e4bb80658c5e243202fc523100901763fa861680b3321c2c840558216235a025c0b3016a183201dc02b11ed005e02a85dd0a9a3ac400b821300b200ec13c85408077153400b80550bba3ac409282130076012c7088ceb08dd012e00b80550a9a1774758812504262dbc01d804b077611cc2548c4300ba157c311862f13520a9202ec38700e6189c31a89a9066e169c042404b8096377a01dc54d002e01542ee8eb1024a084c5b78059195a01fc213842300ba019401d83750c9601b430a403b80ea18c4362803b00cd01760f78b448097012c238405984d2098a005c00b0001005e7a1801680530bb445488cd03ee23f200bc5dd0a9a016402f80291d6209e42148423084e0154222801700ba0d641ba8371096218cc362405d8bba153402c805f00523ac413c842908460154222801700ba0d64036cce300cf1f5c30b405d8a9a177402c805f00523ac413c842908461eac6718358805315344c68028802f17742a68016805302e42ee8055005215342568eb100ce3ac42a08d190c4e18d402e40678c5e188c02ec9a906721b6c0418bbc8053016402f85dd00aa11142a685c0802f005c591802880b315342ee8059069a190a02cc5dd00aa01642158b4504be10a403e830f00ba17742b188bb0c8a185202ec05908561774213805d013e1b1202ec05500b210ac2ee84270962027c5a2825f1a8e0b6c30b40598bba1534321834d1bb901561ae85dd0ebd004e0098000809b0cc402340418082013c026833111650136228804f1245011e129862308a2243a020c451192e114443c8f89110100f610f8000806f349468e87fa806b0f5c4ba40159d0629f2009c00b12d500463158232801f0b7428b400d809e0cda005cf631355001e0e287c68003294c000806700162f640038bd7000200345ea8205166600dc5e8803d07160fd421e84c9073e3a5c36f852f0e3a146c27282868017000403782c6800f0324000c007171a030c5e98007171a01bc5ab8a53000213b42758bdb17b2311c0bb8cc315ea36f4008400194a600041028b3316ae03a40068bd517a60e3423f8059000e2e3403b800f1e72002c33d86f10cb6144c210852f0b7a004c5ed853116f200540bb818515ea) (ReplayFast.packedGroup 6 0x2b94029800706ba1eb202fc0c9089e268202ec62300a6017c029896500ba2594315896b01021b0c39b807d1c3d020602988df12ca0354023835b0101035644280eb19f9020667e890680fb16c4447405d90ce237a02cc0e70bbe0d7402c807d01da01744bb837906ea0fcc31685e501020a5c14e89991b9e035400c800d0642049a040c35d0bbe3f0402983f306ba0202076c7bf12ed032e25184108103041c1ab4059831e016203ec05512ed01664bb80591352096c1ba862b001a340c0a0800080b325dc02c835d0bca015202cc05906ba177c4bb8fc100a9016612e896f00fa063c02c89650b061044125835d0bbe01bc4a285c5073203b43a380810e62032a076c583083a17141cc83c880fb01f42ef89770c2e18741bc82aa81cf364c2ef861d037a33ba065c0e7053d02662d78410811b0584037408b8e3201ba032ccff00c902262a0806e810b00442954079810a1f2203bc63d043501d64ac862312b5012e65483af0aa2361402584da80e7011c5394003824a000a037c11512bd01861b0801d0412054c030830480cf10044a1406599860a7a031c0650c75015602a80531ed5015602a862300c6019c4d8406380aa188c315896b00c618bc316806f111a24844df82e7098201cc1a0807513ba1614393875d0eb618843a386c90e221b1c09784cd118e0da459b88d518c60d443d0878b049627242e289a480eb188c3178921111a18ac4b5824f001a0262039c62300a6112431689bf021624d2037c05500cf188c029862f00bf017c00940558f1a188c029805513520b9c311862b12d61604031862f0c5a019c44e8899098201bc07f8885057e36a435e839d05de225c3c5891e80df188c44c862d113a0b9c031805300de225c1b681011dd501be311862b13c625aa033c6230c5602244b540558c4618ac4b5858100c618bc31680531102245448b804703f616c41ea891300aa0db407e4055922a015407c40638c4618b40f5404b802214a201fcaf7020a09c457e4025808e01ba004c6290bb6163c2ed85910012012c01f8d25004a0cdc31d8063080e23bc1f740258012012c01f8d25004a0fbc22f83bb16de0bdc0314025809600fc689800900ce34740098c431a0a189c20381370049019e10382fb03c6018e31d8407131d0026025803f1a3a004c48e86251a26236c53580671e46089400489c71786018c103818b03c60d1a033c04b007e344c6928d1d0bb61bf452188db002624745358f230012271c5e18e1b0c4e18e41ec8002801300241d883bb08aa263c3de8b6e80c73c8c01f89c71e422f0a025c5db0c3a185c01f801300c6164431286270c76012c31480ef0b1e081c17d800318860ea41ed8ce700ce090c0398319130d01ce01f837d00122f0a033c42d026e0784012c025100d018e2ed861d00e6019c31c803f0bb6004c3148625131e23bc0318951126d019e2ed861d1b7a185c314813100ce3afc20380030a4e0eec26b82c3137204dc140406780ce148428f898f16de0bdc7a140678c4e176c30b8629026218746de803f0026189403381550a2e000c17d83db080e129c216813703c20f1440340678bb618740338073880e163a033c6290c4a36f429380671656221c269807480c700fc00985db0c3a185c248800909a2271c306405d890e016201fc5e30b223b54031803f0c820d94145861d00ba01cc03b854114a2113431182c9001101de30e86170922164462081711c3202ec7f6407380ba01cc2f18591007e0a2c76a861d0b261904031820b0a86310470c89970c3a185c24886250a4e23bc31184d10c190176039803f028e0172039c5e30b2200fc145861d1daa082c4d9403f80ee00fc2f18591041601cc76a839503e6189c311885512b6255428382e111c101de2f186430bc63b5426985910416265a031c5e30b22082c10c806300b215442a580ca807f178c03b803f00c501de38385e30b22082c76a80e51d5601cc3138629066e188c312863b131e159420388db1c22390c49c842d1a0a1d5a031c2190bc6164476a820b00b23f84099845500c501ce023807680bf25dc315814b1f8501767e185e30516187424786170b26190476a8a510c8a01ca02cc05906ba23ac02e800715fe178c318805f091e0b6415c861680bf0d74003805915fe017431888eb00be127446d405f86ba070a02ec35d000e016457f85e3112a23ac68c87c680b3016431a8fc300b218c402f8257000e0d742f1805d06a1017e02c80070c62178c02f800706ba0e0a02cc00706ba178c2c88ed500b201e404586250c6602341c783dd117e35a405f861b04f60e0a046c9a9067200041ae8aff0b5a17ec3fa808d1166145c11f8fdd18862e42046c1030a2e22ca045c00701160d742f1859100be0d42045c08b0bc61644003805c8117001c37c407986ba37fc25c835d1bfe18cc5d18fa906a1016603c862500b101e62f18591000e0d7403c8d970b52057c02f835680f339e41e182790efa16a4045816b0a9101664bb80078c5a01e400385e31daa164431580590c8e15a430a40079daa178c2c8808d0c56001c32685fd1ab20162003c35d06aa178c076835301a6001a03cc62d0c5e178c0468dff045a3b5403c85f9110501e676a83950bc618bc0468dff045a0d747e0862313520ce44b5812d000201e40a280991219052e4b589a91e4a0ce4000890d043e))) (q (q (ReplayFast.packedGroup 6 0xd403780a500b621b426d859300060e6c08980f100ce018422b805f1e7a25d4312803a80df00dc2c9852300de000e001803c80df00dc0ee8f9d0a4622440148213171201bc4b34035806e00d403f80a50a4602c4060808b197202a2060c0b3006d00d602d803480ff030401b810d018a148c034805b07ae224413e8037008e189431c807f14f5031601b810f132d0306087810d014200dc03480a9016700244ba40a991c2224446281f70426259c0378a4c814300dc29189968133329c73f808a80e7088c03940958b622cf2043c3df01cd021638480c08103188c01b407f810a02ca03bc099006d01ce01e81dd0242045c590403d806e18a401b80730012014c4488047100e02e44b68077007a242a03bc21d010e3c9431f859080e7014c448896700e601bc032804714f501ce039807f006e014c4488047167a189c4ad88070a1e3074291895501f6389c42a4073806e014c313895b112203dc039810f100e25542858e1d0e261a1c4878047023e053a039c0531122011c42a807f00e601da03fc03700a60124312896c80ef07745cc407383a6201a032c065014e39fc18140658b26000a031c04700e6145c2f380808027004c7c884dc802700dc3118975006e18a431d801300c60cda009c63d0026187443f8c8100c9004e01b80130012154c31486250c4618ec2c9863d01de3f2c00b8003095601dc632821501da224203bc0370c76164c0778003002e154c0ee805b0c46037c03b8414802700dc2a981dd0b26016c31180df0c76190431e801309b203bc001830501ca019403bc07105e600dc311807f19460352032c0370c4a164c31e8615082e126c1ec40498192259a009c4db0c8218f465084df1d32019402480eb0136004c04e80c51bae0a7a009c0370136209401b86250026001c07580490c8218f42c9812505f63e4405081dd00ee184407687dd0f32216c0548095146a28bc2c3859d114903b60ee8f9d0e1d03ae01b86d1001212d2032c065013718ec01b406580ca137c26d8ca11d32164c17d809b083203aa04dc0370c8218f46e78cff1cfe1b4404d4065806e136c320863d09be164c31280ed00ca1062076ce7f04c903ae01b862504c901fe054880680f701ec03f40e398d60222058c5930161035e02d80d701c5039e0738a74810329ec0408a7481cf29c40418a7281c7019c37d806c81bb2c1c5bd817d1671035e07881730272047205ac0b512c501fe03f80668183030460940d5954e27f451540d3947228dc0408a3e819b2d6c09d8b94818330642988b7a80e300dc31280708113016c04440b1800617aa038c0c112d602c400388b308fa01c41da8964816303040588200818303047ad800712da03262d8889081833d6c00480b5800e259a04cc007016a030404c88ac8183002400388a8816b01c40378009000e273a059c06f139502c61da89e0814b016c26e4095819a2a92042c0711119020e1f4841081030fc4208407d89421042038c5b3082101be2da841080db150c03740678a8e01ba030c42700dd017e215806e80bb153c037405b8a9601ba02cc0470bd90086029802080ab001c113403b800e1b1201bc977000e25ca00bc625004636f400b8031800e224200bc0dd19ba310c26f862700260024003876f002e16c44b3401792ce23144aa895b03f2005a011c00712d9005e2838bc68027310c00480dd014a189c256840d0c4a18ec66e84df01de018462a400d80e21042003c0070c5e0172003c0170432001c2a58054800f005c00385df0c2a18b410c862b001a004c02a84d30302004439e400d80aa005c00385df0c3a0d74315807d0c2a17f416c862d0c5e0284075806d00a61ccc311824712d625bc00680231b9e000406080f500ce23ac07940178c5a015431180850c5a001c315801704ca001c31680170026186c315841707b202bc6d683d2802718ac2fe8012802f188c3cf8037000e015431e803b09ba1b342ee863f00aa00c4311800700da111402985fd0c8a191c30788cf0cc20d441a980951922005c0b74037800e1bf430a861d0bfa3474521401387b2044420840078c5e001c3158c31002618fc1c24013800e18ac7e5400780260d74003837900aa00dc30888eb0c9900de10c854b00de0d742ef8d5706f21efc316862b0c2e17a4311896b12de0d4c0a889450256131403a40138c4600dc009805300aa00c41098155111d00de00383790c22193405880ab017600da009c00706f202ac05d80b100261844326803781a600dc1ac40138c4618b402c85dd19ce185c20885e9002618ac4b5896500a6237c461805b00e9016600980070ece0de402980590c82017c1a98169002e0d4202cc9b9081a102401dc4db00a9005e4b780bb00a637bc31780eb0106003411e89b5176d001e0298007016602fc2ff83770c4618b402a864d09f6159c399896f002e152c26882191cf2228404083730596016401d825f00862642040c5ff06ee193431686230c5e014c15b8359042603ac041800d03aa253a02cc0550e66188c02989a90169001e315805301020ecc45d841101aa03242ef80070432016449b861701ae17a43948077049607cc311896b12de25942d7830680b318ac3ea8dcd0c46016432640d58ece0eac07188448193188c22280810766104445d849f0c5625ac4b7801312ca230c42982b312890206311879e80fb) (ReplayFast.packedGroup 5 0x26c01e80470b2600440ee80250172003477d8e870a7601ac65c80a700d236f404c801d0d6a02b405580af0032007c7d98ef3000e002411983cd12a20004036805700fa2e443b082b1046e00a41378128801b02e401e809b008e00940ee80110b26005405680af04660f8c031804b09ae039c00685e70a2e1e62025c0630136011c05c8015015a08cc2c98011015e0f8c0ee813d0095018e02380b9002a164c00388950b26026c00880af07c600f40128066802b02e401e809b008e0094008801500ee29ea00ac0b9008e077400a813d00bf0204403404b80c61f7200ac03d013600940ee80110b26239426b806f07c2039c00684bd0922005200ec03d013600940ee80111d0e39fc0358cb900d236f404c80ab015e006400e801f1f6626bc02f855108d6012c6a880d080df00f404d80250022164c07084d709aa08b405680bf012e12f4073404780de01c40238009007a01ca038c06f00122232037c03d004a02e401e81dd022e01bc0388b21023602543ff4071807a02042db406f807a045c0ee80790f322c82036cbfb01062ff2033ca1314f229cc2768074802b005408d40618196251a02fc0cb10ad00de003888c802f005c01b4009801200da02dc521006d013e31c8036809718fc0e8403b807a009200fc081003e201a01ac467032100ce4c78036804f164c03a401f807a010453a803d0082007c5ca8027182e050c0a48b5b04562ce2013c037004e330c00f803d008232e429185210c4600cc0668b39008604647b4811718aa03c40ce80af011e2254042808c806700dc01385210a46330c01e8041003e1a946518b39032e03740274027806e00f4020801f172a39fc59c8149019a009c60b401f803e00863148036803f036401e80411986342469b8f4f1a7e31540518b3916b62ee400d8033180a04fc0748c17080a07745f68d4318363024116801f071200045ff83110476031a002c0350042016c01d886d09b602942c980050096017c6618c55190202dc057889500da0224078816d0526233a02fc03b000a077402f803700b6136c1d385930c4a027c7d1808880bf3e7402d803b09b600141d3804b014a01ec44880a1007a0bec084805f1f9e105c387809d03e20a52002c05b0076001426d403b806e164c29181dd1f3a000c04c803b011623940068c6b1ade022201dc0370a46001604c8f9d03ba00140698071147d00162c9800501c5008601b80b3006a016c2c9889100de029401d80a1007a049417c82fb00c2342466e8cff016e3e7444a809300da008408e4061814201bc052805b09b60e9c448897500bf00f417d82f9024a012c02d8e1701ae0084076403b806e)) (q (ReplayFast.packedGroup 4 0x164c4ad855b0009000e2c980030022201c009895b0a1e2d9408f890e8007164c00180148037201c28a8954800303bc0004019809e0002007c00f05e9005619b8000801f0cac000c0210001002e05c80228003164c0058009007a000409a8f27003202e47d3800703462242005c593000204d4016802b026e02f405d8081017208d430583e5007a003c005896c801f0104403400181720004006c0371121000604d80010022016c03a81db001a0204487400d807a0094006805f05ce047c17886c901020c5410f896c801b00f47b04001801e00540038891001a003c00a8009007a000410983f300650006000803b001e00540048239046608c405f84d1005e358c0434015896a007c0408060801f003c00685550bba0f5c7e58007007a0024109800104722242007c081111a00342aa80010076003c6188f2904663c9411883b9015a02fc01784bd07be2314073803f08ce00d43218195027a200a007c78b001d00067b8809b0002010c640801c800300f40068015000e026c6de801f198632e401281770062006c128853b01b6000402d8405005218546ca826f07ae017406f85ef00b208ec5da803915dd00a631e863f033d006e01e800d002a026c00e801b046208f200ecdbd18aa02b40578054802b00246618045042634f41b28240801b) (ReplayFast.packedGroup 3 0xf710016009c00080c30019000600980050a0e003402988910002251c00e872d12cd00060008009002e330c2ee8ce7099e33fc06d8d3d190236541018f7701220d84136829c8003000402980030032000402980b91ee225b40098aa3000e0122004cf71000a02e4004800100ca014c4b68049100e007c545800f0036215400a80108037287400040038006006a00fc003009900760018122802b000c028400f80060efa006c00d002602d2006c00501023d844888f61001a033c7b0800d03f61cec363800e802700247b8401181f6281a002c1db0007020401085930006037c00240038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24083 : (runProg 6 (evenMask 217) (s24083,get4 s24083 0) p24083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h48 h64 h76 h84 h96 h112 h116 h123
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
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
  have good : Claims4 f s24083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R Z6743 u4 4),Z887,Z887⟩,⟨Z1848,Z7737,Z1848,Z1848⟩,Z2862⟩,⟨⟨Z247,(R (R Z5100 u60 60) u84 84),Z247,Z247⟩,⟨Z1107,(R Z6851 u4 4),Z1107,Z1107⟩,(R u7 Z1992 7),Z3428⟩,⟨⟨Z461,(R Z5413 u60 60),Z461,Z461⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z6990 u116 116),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u123 Z2235 123),Z3689⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5668,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u96 96),(R Z7393 u116 116),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z2509 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4874 u60 60) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z6763 u4 4),Z938,Z938⟩,⟨Z1894,(R Z7766 u116 116),Z1894,Z1894⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z309 7),(R Z5168 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z6878 u4 4),Z1129,Z1129⟩,(R u48 Z2035 48),Z3498⟩,⟨⟨Z514,(R (R Z5506 u56 56) u60 60),Z514,Z514⟩,⟨Z1384,Z7072,Z1384,Z1384⟩,Z2276,Z3735⟩,⟨⟨Z704,(R Z5746 u63 63),Z704,Z704⟩,⟨Z1735,Z7492,Z1735,Z1735⟩,Z2632,(R (R (R Z4466 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4939 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z6792 u4 4),Z979,Z979⟩,Z1931,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z5243 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z6896,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2086 57),Z3566⟩,⟨⟨Z552,(R (R Z5598 u32 32) u96 96),Z552,Z552⟩,⟨Z1447,Z7154,Z1447,Z1447⟩,(R (R Z2342 u105 105) u125 125),Z3799⟩,⟨⟨(R u71 Z742 71),(R Z5826 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z7541,Z1760,Z1760⟩,(R (R Z2740 u54 54) u61 61),(R Z4700 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5045 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R Z6815 u4 4),Z1064,Z1064⟩,Z1963,Z3380⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5351 u32 32) u63 63) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u96 96),Z6934,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2187 u105 105) u122 122),Z3641⟩,⟨⟨Z632,(R (R Z5639 u32 32) u96 96),Z632,Z632⟩,⟨(R u126 Z1544 126),(R Z7255 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2440,Z3840⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z6713 u4 4),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1815,Z7601,Z1815,Z1815⟩,(R u126 Z2815 126),(R (R Z4758 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4838 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R Z6749 u4 4),Z907,Z907⟩,⟨Z1857,Z7749,Z1857,Z1857⟩,Z2875⟩,⟨⟨Z269,(R (R (R Z5117 u32 32) u84 84) u96 96),Z269,Z269⟩,⟨Z1112,(R Z6859 u4 4),Z1112,Z1112⟩,(R u7 Z1997 7),Z3441⟩,⟨⟨Z476,(R (R Z5433 u32 32) u96 96),Z476,Z476⟩,⟨Z1341,Z6997,Z1341,Z1341⟩,Z2244,Z3696⟩,⟨⟨Z684,(R Z5679 u63 63),Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z7409 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4184 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4896 u60 60) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z6774 u4 4),Z958,Z958⟩,⟨Z1902,(R Z7813 u116 116),Z1902,Z1902⟩,(R u123 (R u121 Z3048 121) 123)⟩,⟨⟨(R u71 Z318 71),(R (R Z5182 u63 63) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z6884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2059,Z3505⟩,⟨⟨Z519,(R Z5540 u60 60),Z519,Z519⟩,⟨(R Z1388 u89 89),Z7077,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R (R Z2291 u76 76) u112 112),Z3752⟩,⟨⟨(R u7 Z713 7),(R Z5760 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z7510 u116 116),Z1741,Z1741⟩,Z2658,Z4484⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4964 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,(R Z6799 u4 4),Z988,Z988⟩,(R (R Z1949 u46 46) u54 54),(R u123 Z3256 123)⟩,⟨⟨(R u7 Z338 7),(R Z5267 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z6900,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2151,Z3574⟩,⟨⟨Z559,(R (R Z5608 u32 32) u96 96),Z559,Z559⟩,⟨Z1475,Z7178,Z1475,Z1475⟩,(R (R Z2347 u105 105) u125 125),Z3806⟩,⟨⟨(R u71 Z749 71),(R (R Z5835 u56 56) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,Z7568,Z1764,Z1764⟩,(R (R Z2766 u113 113) u125 125),(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5054 u56 56) u60 60),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1073,(R Z6824 u4 4),Z1073,Z1073⟩,Z1971,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z5372 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6939,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2196,Z3647⟩,⟨⟨Z641,(R (R Z5643 u32 32) u96 96),Z641,Z641⟩,⟨Z1553,Z7294,Z1553,Z1553⟩,(R Z2450 u112 112),Z3866⟩,⟨⟨(R u1 Z817 1),(R Z6718 u4 4),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z7623,Z1819,Z1819⟩,Z2825,(R (R (R Z4767 u63 63) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4849 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z6753 u4 4),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1866,Z7753,Z1866,Z1866⟩,Z2914⟩,⟨⟨Z292,(R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96),Z292,Z292⟩,⟨Z1119,(R Z6865 u4 4),Z1119,Z1119⟩,(R u71 Z2013 71),Z3449⟩,⟨⟨Z486,(R Z5453 u63 63),Z486,Z486⟩,⟨Z1358,Z7056,Z1358,Z1358⟩,Z2251,Z3713⟩,⟨⟨Z692,(R Z5700 u60 60),Z692,Z692⟩,⟨(R u65 Z1692 65),Z7434,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z4352⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4905 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z6782 u4 4),(R Z967 u84 84),(R Z967 u84 84)⟩,Z1919,(R u123 (R u121 Z3058 121) 123)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5190 u56 56) u60 60) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z6888,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2072,Z3521⟩,⟨⟨(R Z540 u76 76),(R Z5579 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1402,Z7092,Z1402,Z1402⟩,Z2310,Z3763⟩,⟨⟨(R u7 Z720 7),(R (R Z5786 u56 56) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,Z7522,Z1750,Z1750⟩,Z2670,(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4988 u32 32) u56 56) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z6807 u4 4),Z1044,Z1044⟩,Z1953,Z3321⟩,⟨⟨(R u71 Z361 71),(R Z5308 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),Z6920,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2162 u46 46) u58 58),Z3610⟩,⟨⟨Z599,(R (R (R Z5614 u32 32) u56 56) u96 96),Z599,Z599⟩,⟨(R (R Z1495 u89 89) u125 125),Z7205,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u126 Z2391 126),Z3822⟩,⟨⟨(R u48 Z762 48),(R Z5858 u60 60),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1788,Z7589,Z1788,Z1788⟩,(R (R Z2771 u113 113) u125 125),(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5071 u60 60) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z6840 u4 4),Z1077,Z1077⟩,Z1975,Z3413⟩,⟨⟨(R u65 Z418 65),Z5378,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6955,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2212 u59 59),Z3663⟩,⟨⟨Z649,(R (R (R Z5649 u32 32) u63 63) u96 96),Z649,Z649⟩,⟨Z1590,Z7299,Z1590,Z1590⟩,(R u48 Z2459 48),Z3898⟩,⟨⟨(R u65 Z849 65),(R (R Z6729 u4 4) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z7650 u116 116),Z1824,Z1824⟩,Z2852,(R (R Z4797 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4862 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z6759 u4 4),Z915,Z915⟩,⟨(R Z1870 u116 116),Z7760,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2928 u128 128)⟩,⟨⟨Z296,(R (R Z5155 u60 60) u84 84),Z296,Z296⟩,⟨Z1125,(R Z6869 u4 4),Z1125,Z1125⟩,(R u71 Z2021 71),Z3471⟩,⟨⟨(R Z490 u76 76),(R Z5486 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1373,Z7061,Z1373,Z1373⟩,(R u48 Z2260 48),Z3719⟩,⟨⟨Z700,(R Z5715 u60 60),Z700,Z700⟩,⟨Z1724,(R Z7451 u116 116),Z1724,Z1724⟩,Z2613,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4919 u60 60) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R Z6788 u4 4),Z972,Z972⟩,Z1923,(R u123 Z3107 123)⟩,⟨⟨(R u71 Z329 71),(R Z5206 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6892,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2079,Z3547⟩,⟨⟨Z545,(R (R Z5589 u32 32) u96 96),Z545,Z545⟩,⟨(R (R Z1442 u84 84) u96 96),Z7132,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2323,Z3782⟩,⟨⟨(R u71 Z733 71),(R Z5806 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z7526,Z1754,Z1754⟩,(R Z2689 u56 56),(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5011 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z6811 u4 4),Z1053,Z1053⟩,Z1957,Z3372⟩,⟨⟨(R u71 Z365 71),(R (R Z5341 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z6925,Z1224,Z1224⟩,Z2180,Z3632⟩,⟨⟨Z623,(R (R (R Z5623 u32 32) u60 60) u96 96),Z623,Z623⟩,⟨(R (R Z1499 u89 89) u125 125),Z7223,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2401,Z3830⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5866 u56 56) u60 60),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1797,Z7593,Z1797,Z1797⟩,(R u126 Z2807 126),(R (R Z4750 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5086 u60 60) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6845 u4 4),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u7 Z1984 7),Z3422⟩,⟨⟨Z452,(R Z5388 u60 60),Z452,Z452⟩,⟨Z1326,Z6978,Z1326,Z1326⟩,Z2224,Z3671⟩,⟨⟨Z653,(R Z5660 u56 56),Z653,Z653⟩,⟨Z1595,Z7322,Z1595,Z1595⟩,(R u64 (R u48 Z2464 48) 64),(R Z3996 u76 76)⟩,⟨⟨Z877,(R Z6735 u4 4),Z877,Z877⟩,⟨Z1832,(R Z7695 u116 116),Z1832,Z1832⟩,Z2856,(R (R Z4812 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4835 u32 32) u56 56) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z6744 u4 4),Z895,Z895⟩,⟨Z1851,Z7742,Z1851,Z1851⟩,Z2865⟩,⟨⟨Z263,(R (R (R Z5102 u32 32) u84 84) u96 96),Z263,Z263⟩,⟨Z1108,(R (R Z6854 u4 4) u116 116),Z1108,Z1108⟩,(R u7 Z1993 7),Z3430⟩,⟨⟨Z462,(R Z5414 u63 63),Z462,Z462⟩,⟨(R (R Z1338 u89 89) u122 122),Z6993,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R Z2237 u105 105),Z3690⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5670 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u96 96),Z7398,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u57 Z2512 57),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4875 u63 63) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z6764 u4 4),Z940,Z940⟩,⟨Z1895,(R Z7768 u116 116),Z1895,Z1895⟩,(R u123 (R u121 Z3045 121) 123)⟩,⟨⟨(R u7 Z315 7),(R (R Z5170 u60 60) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z6879 u4 4) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u48 Z2041 48),Z3500⟩,⟨⟨Z515,(R (R Z5508 u60 60) u63 63),Z515,Z515⟩,⟨(R u123 Z1385 123),Z7073,(R u123 Z1385 123),(R u123 Z1385 123)⟩,Z2282,Z3737⟩,⟨⟨Z705,(R Z5749 u63 63),Z705,Z705⟩,⟨Z1736,(R Z7499 u116 116),Z1736,Z1736⟩,(R Z2634 u59 59),(R (R (R Z4467 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4949 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z981,(R Z6793 u4 4),Z981,Z981⟩,Z1937,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z334,(R (R (R Z5245 u32 32) u60 60) u96 96),Z334,Z334⟩,⟨(R u71 Z1171 71),Z6897,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2089 57),Z3568⟩,⟨⟨Z553,(R (R Z5604 u32 32) u96 96),Z553,Z553⟩,⟨Z1461,Z7158,Z1461,Z1461⟩,(R (R Z2344 u105 105) u125 125),Z3800⟩,⟨⟨(R u71 Z745 71),(R Z5827 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z7543,Z1761,Z1761⟩,(R (R Z2741 u54 54) u61 61),(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5046 u63 63),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1067,(R (R Z6816 u4 4) u116 116),Z1067,Z1067⟩,Z1965,Z3382⟩,⟨⟨(R u71 Z370 71),Z5353,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6936,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R Z2188 u122 122),Z3642⟩,⟨⟨Z635,(R (R (R Z5640 u32 32) u56 56) u96 96),Z635,Z635⟩,⟨(R u126 Z1545 126),Z7261,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2443,Z3841⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z6714 u4 4),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1816,Z7608,Z1816,Z1816⟩,(R u126 Z2816 126),(R (R Z4759 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4839 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z6750 u4 4),Z908,Z908⟩,⟨Z1859,Z7750,Z1859,Z1859⟩,Z2876⟩,⟨⟨Z270,(R (R (R Z5119 u32 32) u84 84) u96 96),Z270,Z270⟩,⟨Z1113,(R (R Z6861 u4 4) u116 116),Z1113,Z1113⟩,(R u71 Z2007 71),Z3443⟩,⟨⟨Z483,(R (R (R Z5440 u32 32) u56 56) u96 96),Z483,Z483⟩,⟨Z1346,(R Z6999 u116 116),Z1346,Z1346⟩,Z2246,Z3707⟩,⟨⟨Z685,(R Z5686 u63 63),Z685,Z685⟩,⟨(R u1 Z1666 1),Z7412,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2582 u54 54) u58 58),Z4236⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4899 u60 60) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z6777 u4 4) u116 116),Z961,Z961⟩,⟨Z1905,(R Z7844 u116 116),Z1905,Z1905⟩,(R u123 (R u121 Z3055 121) 123)⟩,⟨⟨(R u71 Z320 71),(R (R Z5185 u60 60) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z6885,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2062,Z3506⟩,⟨⟨Z532,(R Z5549 u60 60),Z532,Z532⟩,⟨Z1394,Z7078,Z1394,Z1394⟩,(R (R Z2293 u76 76) u112 112),Z3753⟩,⟨⟨(R u7 Z714 7),(R Z5766 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z7512,Z1744,Z1744⟩,(R u123 Z2659 123),(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4981 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z6802 u4 4),Z1023,Z1023⟩,(R (R Z1950 u46 46) u54 54),Z3257⟩,⟨⟨(R u7 Z342 7),(R Z5301 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z6901,Z1177,Z1177⟩,(R (R Z2157 u46 46) u58 58),Z3589⟩,⟨⟨Z565,(R (R Z5611 u32 32) u96 96),Z565,Z565⟩,⟨Z1476,Z7192,Z1476,Z1476⟩,(R u126 Z2380 126),Z3808⟩,⟨⟨(R u71 Z751 71),(R Z5854 u56 56),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z7578,Z1765,Z1765⟩,(R (R Z2767 u113 113) u125 125),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5067 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1074,(R Z6829 u4 4),Z1074,Z1074⟩,Z1972,Z3388⟩,⟨⟨(R u1 Z392 1),Z5373,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z6941,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2198,Z3649⟩,⟨⟨Z644,(R (R (R Z5645 u32 32) u60 60) u96 96),Z644,Z644⟩,⟨(R Z1574 u32 32),Z7295,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2451 u112 112),Z3868⟩,⟨⟨(R u1 Z823 1),(R Z6720 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z7633,Z1820,Z1820⟩,(R Z2848 u56 56),(R Z4769 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4850 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z912 u84 84),(R Z6754 u4 4),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1867 u116 116),Z7754,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2920⟩,⟨⟨Z293,(R Z5132 u84 84),Z293,Z293⟩,⟨Z1121,(R Z6866 u4 4),Z1121,Z1121⟩,(R u71 Z2016 71),Z3458⟩,⟨⟨(R Z487 u76 76),(R Z5462 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1363 u59 59),Z7058,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u48 Z2253 48),Z3715⟩,⟨⟨Z693,(R Z5701 u63 63),Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z7442 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z4376⟩⟩,⟨⟨⟨Z35,(R (R (R Z4908 u32 32) u84 84) u96 96),Z35,Z35⟩,⟨(R Z968 u84 84),(R Z6783 u4 4),(R Z968 u84 84),(R Z968 u84 84)⟩,Z1920,(R u123 (R u121 Z3059 121) 123)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5192 u60 60) u63 63) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z6889,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2075,Z3522⟩,⟨⟨(R Z541 u76 76),(R Z5582 u60 60),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1408,Z7097,Z1408,Z1408⟩,(R (R Z2316 u46 46) u61 61),Z3775⟩,⟨⟨(R u7 Z722 7),(R (R Z5788 u60 60) u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,Z7523,Z1751,Z1751⟩,Z2676,Z4600⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4989 u32 32) u60 60) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z6808 u4 4),Z1046,Z1046⟩,Z1954,Z3323⟩,⟨⟨(R u71 Z362 71),(R Z5309 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6922,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2173,Z3611⟩,⟨⟨Z609,(R (R (R Z5615 u32 32) u60 60) u96 96),Z609,Z609⟩,⟨(R (R Z1496 u89 89) u125 125),Z7206,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u126 Z2393 126),Z3823⟩,⟨⟨(R u48 Z771 48),(R Z5859 u63 63),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1789,Z7590,Z1789,Z1789⟩,(R u126 Z2800 126),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5072 u63 63) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z6841 u4 4),Z1079,Z1079⟩,Z1976,Z3415⟩,⟨⟨(R u65 Z424 65),(R Z5379 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6957 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2220,Z3665⟩,⟨⟨Z650,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),Z650,Z650⟩,⟨Z1591,Z7300,Z1591,Z1591⟩,(R u48 Z2461 48),(R Z3973 u76 76)⟩,⟨⟨Z864,(R Z6731 u4 4),Z864,Z864⟩,⟨Z1826,Z7692,Z1826,Z1826⟩,Z2853,(R (R Z4798 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4865 u56 56) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z916 u84 84),(R Z6760 u4 4),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1871,(R Z7761 u116 116),Z1871,Z1871⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z297,(R Z5159 u84 84),Z297,Z297⟩,⟨Z1126,(R (R Z6872 u4 4) u116 116),Z1126,Z1126⟩,(R u71 Z2022 71),Z3472⟩,⟨⟨Z491,(R Z5497 u60 60),Z491,Z491⟩,⟨Z1375,Z7063,Z1375,Z1375⟩,(R Z2266 u60 60),Z3722⟩,⟨⟨Z701,(R Z5723 u60 60),Z701,Z701⟩,⟨Z1726,(R Z7484 u116 116),Z1726,Z1726⟩,Z2619,(R (R (R Z4462 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4922,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,(R Z6789 u4 4),Z974,Z974⟩,Z1924,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z5207 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z6893,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2080 u112 112),Z3550⟩,⟨⟨Z547,(R (R (R Z5595 u32 32) u56 56) u96 96),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u96 96),Z7133,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,Z2325,Z3783⟩,⟨⟨(R u71 Z736 71),(R Z5809 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z7528,Z1755,Z1755⟩,(R Z2690 u60 60),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5018 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z6812 u4 4),Z1054,Z1054⟩,Z1959,Z3373⟩,⟨⟨(R u71 Z366 71),(R (R Z5342 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6927,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2183 u105 105) u122 122),Z3633⟩,⟨⟨Z625,(R (R (R Z5624 u32 32) u63 63) u96 96),Z625,Z625⟩,⟨(R u126 Z1533 126),Z7252,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u48 Z2402 48),Z3833⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5868 u60 60) u63 63),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1799,Z7594,Z1799,Z1799⟩,(R u126 Z2809 126),(R (R Z4752 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5087 u63 63) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z6846 u4 4) u116 116),Z1103,Z1103⟩,(R u7 Z1986 7),Z3424⟩,⟨⟨Z453,(R Z5406 u60 60),Z453,Z453⟩,⟨Z1328,(R Z6980 u116 116),Z1328,Z1328⟩,(R u123 Z2232 123),Z3675⟩,⟨⟨Z654,(R Z5661 u60 60),Z654,Z654⟩,⟨(R Z1600 u96 96),Z7357,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u64 (R u48 Z2471 48) 64),(R Z4004 u76 76)⟩,⟨⟨Z879,(R Z6737 u4 4),Z879,Z879⟩,⟨Z1835,Z7733,Z1835,Z1835⟩,Z2857,(R Z4821 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4836 u32 32) u60 60) u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z6745 u4 4),Z897,Z897⟩,⟨Z1853,Z7743,Z1853,Z1853⟩,Z2866⟩,⟨⟨Z267,(R (R Z5113 u60 60) u84 84),Z267,Z267⟩,⟨Z1109,(R Z6856 u4 4),Z1109,Z1109⟩,(R u7 Z1995 7),Z3433⟩,⟨⟨Z472,(R (R Z5415 u56 56) u60 60),Z472,Z472⟩,⟨(R (R Z1339 u89 89) u122 122),Z6995,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2242,Z3691⟩,⟨⟨Z680,(R Z5671 u63 63),Z680,Z680⟩,⟨Z1605,Z7400,Z1605,Z1605⟩,(R u57 Z2518 57),(R (R Z4177 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4882 u63 63) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z6766 u4 4),Z942,Z942⟩,⟨Z1897,Z7808,Z1897,Z1897⟩,(R u123 (R u121 Z3046 121) 123)⟩,⟨⟨(R u7 Z316 7),(R Z5178 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z6880 u4 4),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2053 u56 56),Z3501⟩,⟨⟨Z517,(R (R (R Z5519 u32 32) u60 60) u96 96),Z517,Z517⟩,⟨(R u123 Z1386 123),Z7074,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R Z2289 u112 112),Z3738⟩,⟨⟨(R u7 Z707 7),(R (R Z5750 u56 56) u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,Z7502,Z1738,Z1738⟩,(R u123 Z2656 123),Z4473⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4950 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z6795 u4 4),Z983,Z983⟩,(R (R Z1945 u46 46) u54 54),(R u123 Z3254 123)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5246 u32 32) u63 63) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6898,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2095 57),Z3569⟩,⟨⟨Z556,(R (R (R Z5606 u32 32) u60 60) u96 96),Z556,Z556⟩,⟨(R (R Z1470 u30 30) u61 61),Z7167,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2345 u125 125),Z3801⟩,⟨⟨(R u71 Z746 71),(R Z5830 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,Z7554,Z1762,Z1762⟩,(R (R Z2744 u54 54) u61 61),(R Z4708 u63 63)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5052 u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1070,(R Z6817 u4 4),Z1070,Z1070⟩,Z1966,Z3384⟩,⟨⟨Z386,(R Z5362 u63 63),Z386,Z386⟩,⟨(R (R Z1234 u84 84) u96 96),Z6937,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2189,Z3644⟩,⟨⟨Z637,(R (R (R Z5641 u32 32) u60 60) u96 96),Z637,Z637⟩,⟨(R u126 Z1546 126),Z7287,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2448 u112 112),Z3854⟩,⟨⟨Z811,(R Z6715 u4 4),Z811,Z811⟩,⟨Z1817,Z7614,Z1817,Z1817⟩,(R u126 Z2818 126),(R (R Z4762 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4847 u60 60) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z6751 u4 4),Z909,Z909⟩,⟨Z1862,Z7751,Z1862,Z1862⟩,Z2877⟩,⟨⟨Z272,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96),Z272,Z272⟩,⟨Z1114,(R Z6863 u4 4),Z1114,Z1114⟩,(R u71 Z2010 71),Z3445⟩,⟨⟨Z484,(R (R (R Z5441 u32 32) u60 60) u96 96),Z484,Z484⟩,⟨Z1347,Z7037,Z1347,Z1347⟩,(R u48 Z2247 48),Z3710⟩,⟨⟨Z686,(R Z5696 u60 60),Z686,Z686⟩,⟨(R u1 Z1672 1),Z7413,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58),(R Z4306 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4901 u56 56) u60 60) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z6779 u4 4),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z7849 u116 116),Z1911,Z1911⟩,(R u123 (R u121 Z3056 121) 123)⟩,⟨⟨(R u71 Z321 71),(R (R Z5186 u63 63) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z6886,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2068,Z3517⟩,⟨⟨Z535,(R Z5557 u60 60),Z535,Z535⟩,⟨Z1396,Z7090,Z1396,Z1396⟩,(R (R Z2294 u76 76) u112 112),Z3754⟩,⟨⟨(R u7 Z716 7),(R Z5777 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z7518,Z1746,Z1746⟩,(R (R Z2662 u113 113) u116 116),Z4536⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4985 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z6804 u4 4) u116 116),Z1030,Z1030⟩,Z1951,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z5302 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z6902,Z1182,Z1182⟩,(R (R Z2159 u46 46) u58 58),Z3595⟩,⟨⟨Z569,(R (R Z5612 u32 32) u96 96),Z569,Z569⟩,⟨Z1481,(R Z7200 u116 116),Z1481,Z1481⟩,(R u126 Z2382 126),Z3818⟩,⟨⟨Z754,(R Z5855 u60 60),Z754,Z754⟩,⟨Z1773,(R Z7586 u116 116),Z1773,Z1773⟩,(R Z2769 u125 125),(R (R (R Z4738 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5068 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1075,(R Z6835 u4 4),Z1075,Z1075⟩,Z1973,Z3390⟩,⟨⟨(R u1 Z398 1),Z5376,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z6942,Z1288,Z1288⟩,Z2207,Z3651⟩,⟨⟨Z646,(R (R (R Z5646 u32 32) u63 63) u96 96),Z646,Z646⟩,⟨(R (R Z1578 u32 32) u63 63),Z7297,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R Z2452 u112 112),Z3875⟩,⟨⟨(R u65 Z840 65),(R Z6724 u4 4),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z7639,Z1821,Z1821⟩,(R (R Z2850 u56 56) u63 63),(R (R (R Z4786 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4857 u60 60) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z6757 u4 4),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u116 116),Z7755,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z294,(R (R Z5136 u60 60) u84 84),Z294,Z294⟩,⟨Z1123,(R (R Z6867 u4 4) u116 116),Z1123,Z1123⟩,(R u71 Z2018 71),Z3469⟩,⟨⟨(R Z488 u76 76),(R Z5471 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1365 u59 59),Z7059,(R Z1365 u59 59),(R Z1365 u59 59)⟩,(R u48 Z2255 48),Z3716⟩,⟨⟨Z695,(R (R Z5706 u56 56) u63 63),Z695,Z695⟩,⟨Z1712,Z7448,Z1712,Z1712⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4909 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z6785 u4 4),Z969,Z969⟩,Z1921,(R u123 (R u121 Z3060 121) 123)⟩,⟨⟨(R u71 Z326 71),(R (R Z5195 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z6890,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2077 u112 112),Z3527⟩,⟨⟨(R Z543 u76 76),(R (R Z5584 u56 56) u60 60),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1424,Z7103,Z1424,Z1424⟩,(R (R Z2318 u46 46) u61 61),Z3778⟩,⟨⟨(R u7 Z723 7),(R Z5794 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z7524,Z1752,Z1752⟩,Z2682,Z4604⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4990 u32 32) u63 63) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z6809 u4 4),Z1049,Z1049⟩,Z1955,Z3325⟩,⟨⟨(R u71 Z363 71),(R (R Z5310 u56 56) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6923,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2175,Z3613⟩,⟨⟨Z620,(R (R (R Z5616 u32 32) u63 63) u96 96),Z620,Z620⟩,⟨(R Z1497 u125 125),Z7212,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2394 126),Z3824⟩,⟨⟨(R u48 Z773 48),(R (R Z5860 u56 56) u60 60),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1790,Z7591,Z1790,Z1790⟩,(R u126 Z2803 126),(R (R Z4748 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z6843 u4 4),Z1082,Z1082⟩,Z1977,Z3417⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5380 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6961,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2222,Z3666⟩,⟨⟨Z651,(R (R (R (R Z5651 u32 32) u56 56) u63 63) u96 96),Z651,Z651⟩,⟨Z1592,Z7302,Z1592,Z1592⟩,(R u64 (R u48 Z2462 48) 64),(R Z3976 u76 76)⟩,⟨⟨Z869,(R Z6732 u4 4),Z869,Z869⟩,⟨Z1829,Z7693,Z1829,Z1829⟩,Z2854,(R (R (R Z4800 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4866 u60 60) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z6761 u4 4),Z917,Z917⟩,⟨Z1879,(R Z7764 u116 116),Z1879,Z1879⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z298,(R (R Z5163 u60 60) u84 84),Z298,Z298⟩,⟨Z1127,(R Z6874 u4 4),Z1127,Z1127⟩,(R u71 Z2023 71),Z3489⟩,⟨⟨(R Z492 u76 76),(R Z5498 u63 63),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u123 Z1376 123),Z7064,(R u123 Z1376 123),(R u123 Z1376 123)⟩,Z2270,Z3729⟩,⟨⟨Z702,(R Z5731 u63 63),Z702,Z702⟩,⟨Z1729,Z7490,Z1729,Z1729⟩,Z2620,(R (R (R Z4463 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4932,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,(R Z6790 u4 4),Z975,Z975⟩,Z1925,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5237 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z6894,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2081 u112 112),Z3563⟩,⟨⟨Z549,(R (R (R Z5596 u32 32) u60 60) u96 96),Z549,Z549⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7135 u116 116),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2330,Z3784⟩,⟨⟨(R u71 Z739 71),(R Z5812 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z7529 u116 116),Z1757,Z1757⟩,Z2719,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5019 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R Z6813 u4 4),Z1058,Z1058⟩,Z1960,Z3375⟩,⟨⟨(R u71 Z367 71),(R (R Z5346 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6928,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R (R Z2185 u105 105) u122 122),Z3635⟩,⟨⟨Z629,(R (R (R Z5630 u32 32) u60 60) u96 96),Z629,Z629⟩,⟨(R u126 Z1535 126),Z7253,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2427 u63 63),Z3835⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5869 u56 56) u60 60),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1813,(R Z7595 u116 116),Z1813,Z1813⟩,(R u126 Z2812 126),(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z6847 u4 4),Z1104,Z1104⟩,(R u7 Z1987 7),Z3425⟩,⟨⟨Z456,(R Z5407 u63 63),Z456,Z456⟩,⟨Z1331,Z6982,Z1331,Z1331⟩,Z2233,Z3677⟩,⟨⟨Z657,Z5663,Z657,Z657⟩,⟨(R Z1601 u96 96),Z7358,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u48 Z2472 48),(R Z4032 u76 76)⟩,⟨⟨Z882,(R Z6738 u4 4),Z882,Z882⟩,⟨Z1845,Z7734,Z1845,Z1845⟩,Z2859,(R (R (R Z4828 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R (R Z6746 u4 4) u116 116),Z899,Z899⟩,⟨Z1855,(R Z7746 u116 116),Z1855,Z1855⟩,Z2874⟩,⟨⟨Z268,(R (R (R Z5115 u32 32) u84 84) u96 96),Z268,Z268⟩,⟨Z1110,(R Z6858 u4 4),Z1110,Z1110⟩,(R u7 Z1996 7),Z3439⟩,⟨⟨Z473,(R Z5429 u60 60),Z473,Z473⟩,⟨(R Z1340 u122 122),Z6996,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u48 Z2243 48),Z3694⟩,⟨⟨Z681,(R Z5678 u60 60),Z681,Z681⟩,⟨Z1659,Z7401,Z1659,Z1659⟩,Z2576,(R (R Z4179 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4892 u60 60) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z6772 u4 4),Z943,Z943⟩,⟨Z1899,(R Z7810 u116 116),Z1899,Z1899⟩,(R u123 (R u121 Z3047 121) 123)⟩,⟨⟨(R u7 Z317 7),(R (R Z5181 u60 60) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z6881 u4 4) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2057,Z3503⟩,⟨⟨Z518,(R (R (R Z5520 u32 32) u63 63) u96 96),Z518,Z518⟩,⟨(R u123 Z1387 123),Z7075,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R (R Z2290 u76 76) u112 112),Z3739⟩,⟨⟨(R u7 Z710 7),(R Z5759 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z7508,Z1740,Z1740⟩,(R u123 Z2657 123),Z4480⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4951 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R Z6796 u4 4),Z985,Z985⟩,(R (R Z1948 u46 46) u54 54),(R u123 Z3255 123)⟩,⟨⟨(R u7 Z337 7),(R Z5257 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z6899 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,Z3570⟩,⟨⟨Z558,(R (R (R Z5607 u32 32) u63 63) u96 96),Z558,Z558⟩,⟨(R (R Z1472 u30 30) u61 61),Z7173,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2346 u105 105) u125 125),Z3805⟩,⟨⟨(R u71 Z748 71),(R Z5831 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z7562 u116 116),Z1763,Z1763⟩,Z2761,(R (R Z4732 u60 60) u63 63)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5053 u63 63),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1072,(R Z6822 u4 4),Z1072,Z1072⟩,Z1969,Z3385⟩,⟨⟨Z387,(R Z5371 u60 60),Z387,Z387⟩,⟨(R u57 Z1239 57),Z6938,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2194,Z3645⟩,⟨⟨Z638,(R (R (R Z5642 u32 32) u63 63) u96 96),Z638,Z638⟩,⟨(R Z1547 u96 96),(R Z7288 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R Z2449 u112 112),Z3861⟩,⟨⟨(R u1 Z814 1),(R Z6716 u4 4),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z7616 u116 116),Z1818,Z1818⟩,Z2821,(R (R (R Z4766 u60 60) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4848 u63 63) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z6752 u4 4),Z910,Z910⟩,⟨(R Z1865 u116 116),(R Z7752 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2908⟩,⟨⟨Z288,(R (R (R (R Z5125 u32 32) u60 60) u84 84) u96 96),Z288,Z288⟩,⟨Z1118,(R Z6864 u4 4),Z1118,Z1118⟩,(R u71 Z2012 71),Z3446⟩,⟨⟨Z485,(R (R (R Z5442 u32 32) u63 63) u96 96),Z485,Z485⟩,⟨Z1349,Z7055,Z1349,Z1349⟩,(R u48 Z2249 48),Z3712⟩,⟨⟨Z687,(R Z5697 u63 63),Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z7421 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),Z4324⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4904 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z6780 u4 4),(R Z966 u84 84),(R Z966 u84 84)⟩,Z1914,(R u123 (R u121 Z3057 121) 123)⟩,⟨⟨(R u71 Z322 71),(R (R Z5188 u60 60) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z6887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2069,Z3519⟩,⟨⟨Z538,(R Z5575 u60 60),Z538,Z538⟩,⟨Z1397,Z7091,Z1397,Z1397⟩,Z2295,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5781 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R Z7520 u116 116),Z1749,Z1749⟩,Z2669,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4986 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z6806 u4 4),Z1032,Z1032⟩,Z1952,Z3319⟩,⟨⟨(R u7 Z344 7),(R Z5306 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),Z6919,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2161 u46 46) u58 58),Z3609⟩,⟨⟨(R Z570 u4 4),(R (R Z5613 u32 32) u96 96),(R Z570 u4 4),(R Z570 u4 4)⟩,⟨Z1487,Z7202,Z1487,Z1487⟩,(R u126 Z2384 126),Z3821⟩,⟨⟨Z758,(R Z5856 u63 63),Z758,Z758⟩,⟨Z1787,Z7588,Z1787,Z1787⟩,(R (R Z2770 u113 113) u125 125),(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5070 u56 56) u84 84),Z194,Z194⟩,⟨Z1076,(R (R Z6837 u4 4) u116 116),Z1076,Z1076⟩,Z1974,Z3412⟩,⟨⟨(R u65 Z415 65),Z5377,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6949,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2210 u59 59),Z3661⟩,⟨⟨Z647,(R (R (R Z5648 u32 32) u60 60) u96 96),Z647,Z647⟩,⟨(R Z1579 u63 63),Z7298,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2453,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z6727 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z7641 u116 116),Z1823,Z1823⟩,(R Z2851 u63 63),(R (R Z4796 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4859 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R Z6758 u4 4),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1869 u116 116),Z7759,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z295,(R (R Z5146 u60 60) u84 84),Z295,Z295⟩,⟨Z1124,(R Z6868 u4 4),Z1124,Z1124⟩,(R u71 Z2019 71),Z3470⟩,⟨⟨(R Z489 u76 76),(R Z5479 u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1372,Z7060,Z1372,Z1372⟩,Z2257,Z3718⟩,⟨⟨Z699,(R (R Z5707 u60 60) u63 63),Z699,Z699⟩,⟨Z1723,Z7449,Z1723,Z1723⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4911 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z6786 u4 4),Z971,Z971⟩,Z1922,(R u123 Z3069 123)⟩,⟨⟨(R u71 Z327 71),Z5198,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z6891,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2078 u112 112),Z3545⟩,⟨⟨(R Z544 u76 76),(R (R Z5588 u32 32) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z7124,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R (R Z2320 u46 46) u61 61),Z3780⟩,⟨⟨(R u7 Z725 7),(R Z5805 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z7525,Z1753,Z1753⟩,(R (R Z2687 u56 56) u60 60),(R Z4619 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5009 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z6810 u4 4),Z1051,Z1051⟩,Z1956,Z3326⟩,⟨⟨(R u71 Z364 71),(R Z5325 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z6924,Z1212,Z1212⟩,Z2177,Z3620⟩,⟨⟨Z621,(R (R (R Z5622 u32 32) u56 56) u96 96),Z621,Z621⟩,⟨(R (R Z1498 u89 89) u125 125),Z7217,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R Z2396 u112 112),Z3825⟩,⟨⟨(R Z779 u32 32),(R Z5864 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1791,Z7592,Z1791,Z1791⟩,(R u126 Z2806 126),(R (R Z4749 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5078 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z6844 u4 4),Z1088,Z1088⟩,(R u7 Z1981 7),Z3420⟩,⟨⟨Z440,(R Z5381 u63 63),Z440,Z440⟩,⟨Z1325,Z6972,Z1325,Z1325⟩,(R u123 Z2223 123),Z3670⟩,⟨⟨Z652,(R (R (R (R Z5652 u32 32) u60 60) u63 63) u96 96),Z652,Z652⟩,⟨Z1594,Z7303,Z1594,Z1594⟩,(R u48 Z2463 48),(R Z3992 u76 76)⟩,⟨⟨Z875,(R Z6733 u4 4),Z875,Z875⟩,⟨Z1830,Z7694,Z1830,Z1830⟩,Z2855,(R Z4802 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4867 u63 63) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z6762 u4 4) u116 116),Z926,Z926⟩,⟨Z1893,Z7765,Z1893,Z1893⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),(R Z5167 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z6876 u4 4) u116 116),Z1128,Z1128⟩,Z2030,Z3491⟩,⟨⟨Z503,(R Z5504 u60 60),Z503,Z503⟩,⟨(R u123 Z1377 123),Z7070,(R u123 Z1377 123),(R u123 Z1377 123)⟩,Z2271,Z3733⟩,⟨⟨Z703,(R Z5741 u60 60),Z703,Z703⟩,⟨Z1734,Z7491,Z1734,Z1734⟩,Z2623,(R (R (R Z4464 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4936 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R (R Z6791 u4 4) u116 116),Z977,Z977⟩,Z1928,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5238 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z6895,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2082 u112 112),Z3564⟩,⟨⟨Z550,(R (R (R Z5597 u32 32) u63 63) u96 96),Z550,Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z7141,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,Z2336,Z3787⟩,⟨⟨(R u71 Z740 71),(R (R Z5814 u56 56) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z7530,Z1759,Z1759⟩,Z2735,Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5020 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R Z6814 u4 4),Z1060,Z1060⟩,Z1961,Z3376⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5350 u32 32) u60 60) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),Z6932,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2186 u105 105) u122 122),Z3637⟩,⟨⟨Z631,(R (R (R Z5631 u32 32) u63 63) u96 96),Z631,Z631⟩,⟨(R u126 Z1536 126),Z7254,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2439,Z3837⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5872 u56 56) u60 60) u63 63),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1814,Z7596,Z1814,Z1814⟩,(R u126 Z2813 126),(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5093 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z6849 u4 4),Z1105,Z1105⟩,(R u7 Z1990 7),Z3427⟩,⟨⟨Z459,(R Z5411 u63 63),Z459,Z459⟩,⟨(R (R Z1336 u89 89) u122 122),Z6988,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u123 Z2234 123),Z3679⟩,⟨⟨Z663,Z5666,Z663,Z663⟩,⟨(R Z1602 u96 96),Z7359,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u64 (R u48 Z2474 48) 64),Z4076⟩,⟨⟨Z885,(R Z6741 u4 4),Z885,Z885⟩,⟨Z1846,Z7736,Z1846,Z1846⟩,Z2860,(R (R (R Z4832 u32 32) u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24083 ok24083)
