import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s33386 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8560090972305744085012) (lf 90117)) (node (lf 1335331) (lf 10939727936) (lf 7969840217733447778360) (lf 1335331)) (node (lf 8389107741) (lf 1080956277599633448) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 111057050402890) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3227987) (lf 107756703318052) (lf 11476885643)) (node (lf 102816082649227) (lf 8043537100045640073232) (lf 8560280149878373056580) (lf 102816082649227)) (node (lf 7047159889) (lf 9298113871936450363438) (lf 7047159889) (lf 7047159889)) (node (lf 15772246187) (lf 129749620129800) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 119857706909763) (lf 91264834207782) (lf 5570207763)) (node (lf 26941055115281) (lf 774711497837576216) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605361361107) (lf 9298140914424935563348) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 972886377069330440) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111115) (lf 92369916461096) (lf 1044936275599491120) (lf 14698111115)) (node (lf 9076653869361651826838) (lf 7600833263271384809500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376788) (lf 12818186276) (lf 14564376788) (lf 14564376788)) (node (lf 1056863) (lf 6936804511016068513804) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3408175) (lf 7969840197942238478356) (lf 1204363)) (node (lf 96218610196615) (lf 1080980469741125716) (lf 972878680488017976) (lf 96218610196615)) (node (lf 1564855) (lf 819749698234925100) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1044953867785855064) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3318163) (lf 1044932977064558628) (lf 95118293049483)) (node (lf 33538124898317) (lf 7600842263873569800208) (lf 1044950569250865232) (lf 33538124898317)) (node (lf 13893197963) (lf 9298239977124063477814) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 97859890708488) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946329107) (lf 963859940119330832) (lf 1062940778772955174) (lf 1946329107)) (node (lf 92487031319406406267060242) (lf 837765192095219736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241853525) (lf 6375637000) (lf 6241853525) (lf 6241853525)) (node (lf 8121147495) (lf 1044956066809085960) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186389) (lf 1135014320024813612) (lf 1044942872669356080) (lf 103914386186389)) (node (lf 8120639529) (lf 954848888547180572) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 127550328922148) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049406) (lf 8560181039900245147660) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 990873288056635412) (lf 4630814725)) (node (lf 26940786663433) (lf 702640708586242064) (lf 891816085681651772) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 8855392013067104190508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 990868890009567240) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3457393) (lf 972880879511109668) (lf 3154255887)) (node (lf 130303739125901) (lf 954842291477413904) (lf 130303739125901) (lf 130303739125901)) (node (lf 129757137682572) (lf 981901273039798336) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 972875381952888840) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 13086752792) (lf 7453331375972059414570) (lf 3691192343)) (node (lf 3422855189) (lf 8053587992) (lf 3422855189) (lf 3422855189)) (node (lf 8117540287063797563540) (lf 129749620613128) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615707) (lf 846753699786424332) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 1135002774548742190) (lf 1044953867785797680) (lf 8117414157133615890572)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 120952655151152) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 891794094777729044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677860873) (lf 3457353) (lf 91264834125860) (lf 1677860873)) (node (lf 128105521160359) (lf 6862891436130552741904) (lf 7748524331441874059332) (lf 128105521160359)) (node (lf 5436399685) (lf 9297978763947629002798) (lf 5436399685) (lf 5436399685)) (node (lf 131957033582760) (lf 1044916484389896200) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 44531361882121) (lf 3391869) (lf 118753162035236) (lf 44531361882121)) (node (lf 131403384938639) (lf 8043744265628499492880) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 954876378753957966) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991998988336) (lf 103359462211592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252200188107210772) (lf 107212853215260) (lf 8707908131370195288106) (lf 84628054252200188107210772)) (node (lf 30239992635415) (lf 1080983764853276696) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 860280997248581652) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389369917) (lf 7969759128750899150860) (lf 8389369917) (lf 8389369917))) (node (node (lf 1269903) (lf 981886984287633466) (lf 8117414167024857743410) (lf 1269903)) (node (lf 35738222026781) (lf 8043618178033072422952) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752254075040) (lf 1044938474623066172) (lf 140752254075040) (lf 140752254075040)) (node (lf 3408153) (lf 846758097833033748) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3326245) (lf 7453313349478921994260) (lf 90119)) (node (lf 417827) (lf 138546787147840) (lf 7305793459875714990136) (lf 417827)) (node (lf 139100906021021) (lf 6862972516317008347180) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 115455096930384) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3424599) (lf 115454224236580) (lf 1155085)) (node (lf 8633913991695816810658) (lf 6420241635954756255760) (lf 990900775847329862) (lf 8633913991695816810658)) (node (lf 12101532535098593296452) (lf 981880384332185646) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 68727060930605) (lf 891803990382395400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 6936804525309719674918) (lf 10403094675)) (node (lf 62125695672337) (lf 954855485616750616) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 8855419057754612645974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126035163082014898) (lf 111056043720712) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 51129505521677) (lf 837764099630121004) (lf 909830483788398640) (lf 51129505521677)) (node (lf 3825655849) (lf 774704905868115996) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 105015977410596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 7969822179145682452492) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3211569) (lf 7305793440084505690132) (lf 1597587)) (node (lf 100617059360903) (lf 1080981569252753494) (lf 8117513249515194957880) (lf 100617059360903)) (node (lf 96718788228421268288241696) (lf 9297996777246626889772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 129757943210180) (lf 666609712007053320) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 9731940485) (lf 3260771) (lf 891813885987192868) (lf 9731940485)) (node (lf 26941055082509) (lf 783705508053106704) (lf 1062968266563715152) (lf 26941055082509)) (node (lf 15906463941) (lf 7822347331036307374138) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 108856349163528) (lf 16175177901) (lf 16175177901))) (node (node (lf 5704458261) (lf 1080971122617221136) (lf 882798990016774186) (lf 5704458261)) (node (lf 133603213598867) (lf 1080959575597105176) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820693) (lf 107758515421192) (lf 6241820693) (lf 6241820693)) (node (lf 113038991888536552793096246) (lf 666609713886167052) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 103914654638229) (lf 107214061174830) (lf 972886377069330480) (lf 103914654638229)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788973043740) (lf 882796792805621798) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067521) (lf 990868890010124300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 107762072780933) (lf 3440961) (lf 8117513229723985657876) (lf 107762072780933)) (node (lf 57727112241161) (lf 819734300642705424) (lf 8560199080687033729084) (lf 57727112241161)) (node (lf 1026937276495052932) (lf 963864886311043116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 747678904554258440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 3277173) (lf 891820483057057828) (lf 9731956875)) (node (lf 129753983303820) (lf 79172890787856) (lf 129753983303820) (lf 129753983303820)) (node (lf 44535523139655) (lf 981902372551442496) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 882806686598234120) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 117660831105048) (lf 8707709972986590625834) (lf 12282159251)) (node (lf 4094107669) (lf 981897974504865816) (lf 4094107669) (lf 4094107669)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 945832893064970252) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 107214598045750) (lf 1062977062656868400) (lf 778273)) (node (lf 103916399583387) (lf 7822194198753371848744) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353237) (lf 882810542271004722) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 990873288056274964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138699) (lf 3244363) (lf 828755793682972708) (lf 1138699)) (node (lf 127555698237606) (lf 7895909104260166680592) (lf 8707755023276515573828) (lf 127555698237606)) (node (lf 5973352519) (lf 927837185984954414) (lf 5973352519) (lf 5973352519)) (node (lf 8255283307) (lf 3221520392) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 990907372917112868) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 8855419019271705673744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 963883578008715342) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 1044938474622779400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 963859940924637212) (lf 97861903990832) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 138546787581976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 882810540257738772) (lf 1777753) (lf 1777753)) (node (lf 139105067049149) (lf 846753699786522636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 1135014320964337722) (lf 8560172053591711318066) (lf 1564815)) (node (lf 8389107771) (lf 1080956277062369320) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 107758515519556) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 81369229557780) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 8117396136133673811988) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 981897979403911246) (lf 8117450199120411656248) (lf 88255274378863047984037892)) (node (lf 138551150198940) (lf 7895990184446622285868) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 127556167467088) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3359067) (lf 129749620228132) (lf 24740957921293)) (node (lf 1417261) (lf 7600833256674315042832) (lf 8560280150977884684358) (lf 1417261)) (node (lf 50033081278475) (lf 1135002771931463726) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 1062940778772611080) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 62126769446929) (lf 819749693805658136) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 1080983765390327898) (lf 1744981) (lf 1744981)) (node (lf 8389599333) (lf 120952453726216) (lf 8389599333) (lf 8389599333))) (node (node (lf 51131384569869) (lf 954857689941966892) (lf 1044938474622779440) (lf 51131384569869)) (node (lf 35737953558553) (lf 7822203199355556839452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820241098) (lf 111063492804644) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105583) (lf 846753701128798220) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 8117450179329202356244) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1080983768276009050) (lf 8707854095871248138296) (lf 8486322021408760414342)) (node (lf 581699) (lf 1080958476085624876) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 801717702841434120) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3178861) (lf 990893079265738788) (lf 95118293049477)) (node (lf 59926672416781) (lf 7896026197850478526480) (lf 8117540285406610391122) (lf 59926672416781)) (node (lf 15906463885) (lf 9298113878533520130106) (lf 15906463885) (lf 15906463885)) (node (lf 9298240007368016167084) (lf 118753161773064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85771907383428) (lf 1135014318145765392) (lf 1044928579018031146) (lf 85771907383428)) (node (lf 1089973376418857106) (lf 954863182198259736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307530389) (lf 12818448392) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 111056043720752) (lf 121506572181645)) (node (lf 1515702) (lf 8043735265026314502172) (lf 1515702) (lf 1515702)) (node (lf 16980353243) (lf 93464864358442) (lf 16980353243) (lf 16980353243)) (node (lf 17249050865) (lf 8560262104693537964044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 8707836061681529323540) (lf 4765048839)) (node (lf 31338833158153) (lf 963849490866044944) (lf 1044938474622943292) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 9298239971626505338924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161833) (lf 828743699054886920) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745222795) (lf 3424633) (lf 1062957271447273508) (lf 11745222795)) (node (lf 26941189349415) (lf 8043708236831480463376) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 119854821228608) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 945857082320945160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429905047) (lf 13087211544) (lf 891806190077001770) (lf 14429905047)) (node (lf 466965) (lf 963886874261880856) (lf 466965) (lf 466965)) (node (lf 103367511432038939215052822) (lf 882782499154460684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 747674507178983436) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 1080963977066709046) (lf 828760193340211250) (lf 188431)) (node (lf 7010609527555859234970) (lf 783718698434543656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 97862910869554) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033385995) (lf 3359055) (lf 93463857414180) (lf 5033385995)) (node (lf 32438747504683) (lf 6346436645261274316816) (lf 1044942872669454404) (lf 32438747504683)) (node (lf 5973270537) (lf 95665565204526) (lf 5973270537) (lf 5973270537)) (node (lf 16040960235) (lf 107756703219720) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849055752) (lf 3473791) (lf 1044956066809085988) (lf 82209907429036952849055752)) (node (lf 62125695688749) (lf 9298239956233342550032) (lf 62125695688749) (lf 62125695688749)) (node (lf 102158438020456222141603906) (lf 1080977168320561230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 945863679390810120) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6107389979) (lf 107212853674012) (lf 846777889042399280) (lf 6107389979)) (node (lf 135802102669491) (lf 8043537106642709839900) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 105013293219860) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606910172) (lf 76971183046668) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214830097) (lf 117658683621440) (lf 972875381953134642) (lf 2214830097)) (node (lf 4362575917) (lf 927833890268758056) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1044942872669577284) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1044916484390125588) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 7305757411287486660628) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 963886879429279828) (lf 7969885253729721565240) (lf 88859811120685952419553314)) (node (lf 516155) (lf 819749694476828716) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 990907373118521426) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 891810587452260388) (lf 9887652997285959254020)) (node (lf 59926672416811) (lf 774698308798349328) (lf 1062960569982255178) (lf 59926672416811)) (node (lf 12175328519691862294538) (lf 1080963973643763766) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 882798990016725000) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 107212047908880) (lf 7969876236634862157862) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1080958476085461016) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 120959097626716) (lf 51132995624981) (lf 51132995624981)) (node (lf 991317) (lf 990907372917112840) (lf 991317) (lf 991317))) (node (node (lf 85837127663781805736280076) (lf 1080971124496269356) (lf 107757508788272) (lf 85837127663781805736280076)) (node (lf 4362543145) (lf 819740898383806492) (lf 4362543145) (lf 4362543145)) (node (lf 1126020317460381850) (lf 115455096930340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056383) (lf 882782498147827724) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 31338833174565) (lf 1135039058432458864) (lf 7969876248729490063420) (lf 31338833174565)) (node (lf 1630403) (lf 8855364991469339918380) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 891789696731021320) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3342701) (lf 891816085010481188) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 837748699823554576) (lf 8707908158857985982556) (lf 59927477723149)) (node (lf 15906611341) (lf 981897974504865856) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 828760191729549320) (lf 7449731119) (lf 7449731119))) (node (node (lf 954848892909928580) (lf 95668450738200) (lf 828755795293700138) (lf 954848892909928580)) (node (lf 3825623061) (lf 113254932676632) (lf 3825623061) (lf 3825623061)) (node (lf 121510599237781) (lf 118753631862792) (lf 121510599237781) (lf 121510599237781)) (node (lf 8120901689) (lf 765688905285795852) (lf 8120901689) (lf 8120901689))) (node (node (lf 8117288054694580748428) (lf 95665565057059) (lf 127550328799280) (lf 8117288054694580748428)) (node (lf 1531963) (lf 8855401011470265925660) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 103360468844592) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 801722100888141844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 91262686642212) (lf 13355901063)) (node (lf 57728186064937) (lf 6198808649475800924176) (lf 8707836083671761879100) (lf 57728186064937)) (node (lf 963883583311200390) (lf 7822239238048180518958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 81369229328392) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892968591) (lf 3539321) (lf 1062958370958917668) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 8043735258429244735504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130855776895174) (lf 138546787582016) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129722499121) (lf 1062950674377408520) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 783715955829489692) (lf 990885382684540970) (lf 31337759285257)) (node (lf 303125) (lf 1135023662652096536) (lf 303125) (lf 303125)) (node (lf 119311441649815) (lf 990868890211549196) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 6936741460621285212172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 107214866481210) (lf 8707691962986127622194) (lf 1319063)) (node (lf 9224227823600260169882) (lf 9297942731852075089960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248788641) (lf 1044940129259290680) (lf 17248788641) (lf 17248788641)) (node (lf 3457297) (lf 8560036929110215540756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11476770955) (lf 3490127) (lf 1062942977795899428) (lf 11476770955)) (node (lf 102816082665643) (lf 756683906530738192) (lf 8560235113882099269700) (lf 102816082665643)) (node (lf 5436383241) (lf 7896161322331974303790) (lf 5436383241) (lf 5436383241)) (node (lf 16040943819) (lf 115454224138248) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662170764) (lf 94568939282476) (lf 765703201487142950) (lf 87970662170764)) (node (lf 35737416622097) (lf 85766202163224) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 963886876543598676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 942131) (lf 1062957271447273480) (lf 942131) (lf 942131))) (node (node (lf 14698127515) (lf 819747502097350696) (lf 101160438923312) (lf 14698127515)) (node (lf 135801968418983) (lf 6420241642551826022428) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 972882532805312532) (lf 5973385241) (lf 5973385241)) (node (lf 1139548160517701820) (lf 1044912086343614476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4362346513) (lf 131948912050211) (lf 8560262125584258891826) (lf 4362346513)) (node (lf 68723839311917) (lf 8855401018067335692328) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 972886383981690950) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 7231925398996240449556) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 8707664924895688933396) (lf 155653)) (node (lf 303139) (lf 13087211584) (lf 8117414170323392626744) (lf 303139)) (node (lf 68723570745373) (lf 9298239969427482083368) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3277139) (lf 108856349163556) (lf 13624369291)) (node (lf 129205167055019) (lf 8855193839290336739344) (lf 8707854102468317904964) (lf 129205167055019)) (node (lf 5973352457) (lf 8855401021365870575662) (lf 5973352457) (lf 5973352457)) (node (lf 1941613) (lf 91262686642184) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 89619861536784) (lf 1044926379994775590) (lf 3422773267)) (node (lf 62125695672361) (lf 783718697226534936) (lf 62125695672361) (lf 62125695672361)) (node (lf 133605361377491) (lf 1080980466855444564) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 990900775847247880) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698373275) (lf 1135014319756378152) (lf 1062950674377408560) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 105015306240036) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 7231952416195958210572) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3457327) (lf 8117414150532183326740) (lf 1335435)) (node (lf 127005338443943) (lf 116561319755860) (lf 1044936275599687736) (lf 127005338443943)) (node (lf 1564847) (lf 9297978762848117375020) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 1044956066809110620) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3514795) (lf 1062947375842476068) (lf 10537246859)) (node (lf 59927477723179) (lf 7822203192758487072784) (lf 1062964968028782672) (lf 59927477723179)) (node (lf 15772377291) (lf 954865381221597242) (lf 15772377291) (lf 15772377291)) (node (lf 132507057823917) (lf 101158828245000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1946361877) (lf 963877532305375248) (lf 801734195516145706) (lf 1946361877)) (node (lf 102816619585683) (lf 95661806960664) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385285) (lf 12818186248) (lf 5973385285) (lf 5973385285)) (node (lf 8121147479) (lf 1062970465587003400) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 819750800632234030) (lf 1062957271447273520) (lf 121506572230805)) (node (lf 8120639513) (lf 1080949679992602652) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 129755190755364) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 8707754992490189996044) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 1044916484390387732) (lf 10000375941)) (node (lf 57727649128487) (lf 756683904919994384) (lf 8560181066288524214332) (lf 57727649128487)) (node (lf 15369674949) (lf 954857687056285740) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1044912086343319560) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3482023) (lf 990895278289027108) (lf 5301739535)) (node (lf 130304812884109) (lf 963849490866372624) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970471896088716) (lf 1080980466318344256) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 1044932977064558600) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 113260637044760) (lf 846770193803214890) (lf 5838675991)) (node (lf 417829) (lf 138546787123224) (lf 417829) (lf 417829)) (node (lf 990910679573217428) (lf 860268902083624972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 1135014320159031342) (lf 1062968266563715120) (lf 270363)) (node (lf 103916399648939) (lf 6420241649148895789096) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072797) (lf 129755190755376) (lf 2072797) (lf 2072797)) (node (lf 3285391) (lf 81369229459476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 3490121) (lf 1044926379994693668) (lf 2751602697)) (node (lf 12349415590) (lf 702640711002193936) (lf 7969885260326791331908) (lf 12349415590)) (node (lf 5973270597) (lf 7822257252446690033710) (lf 5973270597) (lf 5973270597)) (node (lf 131957033566376) (lf 1062930883167813640) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 44533509398541) (lf 3416479) (lf 120952453726244) (lf 44533509398541)) (node (lf 855780147877691534) (lf 8855401004873196158992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965263) (lf 9298113889528636407886) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 945859281344233480) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054252196339615170568) (lf 927831143905607708) (lf 828760191729549360) (lf 84628054252196339615170568)) (node (lf 65424633258023) (lf 119854821228568) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068054) (lf 105013292957716) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68726792364093) (lf 8707628891700623392780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 8707709977384637136946) (lf 1564827)) (node (lf 68723839311931) (lf 837761897721184296) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181671584) (lf 891820491177246788) (lf 17181671584) (lf 17181671584)) (node (lf 3424537) (lf 882786895388868628) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 828743700665794580) (lf 155659)) (node (lf 1368227) (lf 138551552344128) (lf 882806687403638840) (lf 1368227)) (node (lf 139100905906333) (lf 783720897457799212) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990819) (lf 118760074313808) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 3473751) (lf 118753161773092) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 6715389541134645952528) (lf 1044943972181082182) (lf 8633859947400709554314)) (node (lf 12101532535097922191368) (lf 9298140893534214635566) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13429788193594314408036) (lf 909818389160312840) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 35737416572945) (lf 1080956277062172696) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 981902374564741206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 991347) (lf 1062960569982205960) (lf 991347) (lf 991347))) (node (node (lf 33537050976269) (lf 94568939257900) (lf 103359462211632) (lf 33537050976269)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 107764957872164) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 7231970430594467725324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 882786896194338836) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 117660831383638) (lf 8117540271112959230008) (lf 127005875364007)) (node (lf 96718788228421268288176160) (lf 927836086473326636) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 76968229961736) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3309923) (lf 101160438923300) (lf 95118293082253)) (node (lf 59926672416805) (lf 9297942718657935556624) (lf 1044956066809086032) (lf 59926672416805)) (node (lf 13624713357) (lf 7896134307331279798330) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 111055640854536) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704491029) (lf 89619862323216) (lf 891806189405732906) (lf 5704491029)) (node (lf 837769598262853778) (lf 95665565057048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 108864469516296) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 6567707499954620760076) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506840682645) (lf 927837191689322542) (lf 990900775847247920) (lf 121506840682645)) (node (lf 66524279021593) (lf 8855364982673246896156) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846287667228) (lf 91265841102886) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658034801) (lf 1044912086343876620) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 8560235087493820203028) (lf 2617319431)) (node (lf 31339370061861) (lf 837748699420622864) (lf 8707773033276978577468) (lf 31339370061861)) (node (lf 1630279) (lf 8855419034664868462636) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 765693303332175880) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3252619) (lf 107757508788260) (lf 9731956871)) (node (lf 1062952877763674252) (lf 1134986279256588304) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 1080981565829988416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 891813885987192840) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 119859854393368) (lf 882798990822244394) (lf 14429642899)) (node (lf 499769) (lf 1080977167783411736) (lf 499769) (lf 499769)) (node (lf 65426781003799) (lf 765688908842614796) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599003) (lf 972854491231846412) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 927841589735833654) (lf 6936804531906789441586) (lf 221207)) (node (lf 138001394393259) (lf 8855211866882985787432) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832803997) (lf 882803389875388466) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1044916484390027284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3260747) (lf 846770192460890148) (lf 1006739467)) (node (lf 127555698237606) (lf 8855139796094808195088) (lf 945863679390908484) (lf 127555698237606)) (node (lf 7047094343) (lf 954858784151830574) (lf 7047094343) (lf 7047094343)) (node (lf 7315742795) (lf 97859890610184) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429028706310520840) (lf 3359103) (lf 1062964968028782628) (lf 82209907429028706310520840)) (node (lf 26941189365801) (lf 981863891657768976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271052884099088) (lf 9298122896727891165262) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837160) (lf 1062952873400696840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 972875381952888880) (lf 1946378259)) (node (lf 93696104730989123407757334) (lf 6346436651858344083484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 882786897200971796) (lf 5973401685) (lf 5973401685)) (node (lf 141304224653501) (lf 882782497342357516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900466610318) (lf 113260637044800) (lf 8707746006181656166450) (lf 855771900466610318)) (node (lf 33539064438813) (lf 92367030321192) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 945837291111579668) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 8560117993903508357140) (lf 1204357)) (node (lf 1368103) (lf 1080977171206242382) (lf 8560172056890246201400) (lf 1368103)) (node (lf 1135011022429847708) (lf 8855220876281263800364) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 860261) (lf 127550328922192) (lf 860261) (lf 860261))) (node (node (lf 24740957888517) (lf 3391835) (lf 828760191729549348) (lf 24740957888517)) (node (lf 26941055131685) (lf 7822194185559232315408) (lf 8707908146763358076998) (lf 26941055131685)) (node (lf 12175328519692063694914) (lf 927841584031465526) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 93461709930504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 846767994779959334) (lf 12013756563)) (node (lf 91882494649641645491191848) (lf 94562295316504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5973385299) (lf 9298239996915272777818) (lf 5973385299) (lf 5973385299)) (node (lf 8389599317) (lf 127550328799240) (lf 8389599317) (lf 8389599317))) (node (node (lf 85835946946058649289785356) (lf 963864889196724268) (lf 1062952873400696880) (lf 85835946946058649289785356)) (node (lf 66524816023607) (lf 8855220867485170778140) (lf 66524816023607) (lf 66524816023607)) (node (lf 990912328639266970) (lf 12818448420) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105535) (lf 8560136003903971360780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 8560172037099036901396) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 119857707155546) (lf 8707908139066776682552) (lf 8486322024707295297670)) (node (lf 614467) (lf 94566053576748) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 828739301008310280) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246853) (lf 3244397) (lf 1044936275599491108) (lf 10537246853)) (node (lf 33538124849165) (lf 8855256889685120040976) (lf 8560280157574954451026) (lf 33538124849165)) (node (lf 15906611397) (lf 9298239979323086733370) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 120952453464072) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 107212852920344) (lf 1062942977795948586) (lf 954848892909928580)) (node (lf 8929061901273685835922) (lf 100063611633688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 6375997448) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 666609716033650700) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730837) (lf 981880387217866798) (lf 115454224498736) (lf 121508719730837)) (node (lf 12416630952) (lf 8855392004271011168284) (lf 12416630952) (lf 12416630952)) (node (lf 14832853149) (lf 1044928579018416170) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 8707836057283482812428) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8560280123490093989908) (lf 11208351879)) (node (lf 57728185999397) (lf 1080943082922508304) (lf 1062952873400860732) (lf 57728185999397)) (node (lf 127008023109831) (lf 1135001672419835948) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 846758097832804360) (lf 8121032745) (lf 8121032745))) (node (node (lf 13892706443) (lf 3449251) (lf 108857020432420) (lf 13892706443)) (node (lf 25841409253391) (lf 8855364976076177129488) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 1135026961187029056) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 972878680487821320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 138549404860440) (lf 8707755008982864412714) (lf 963870385950048390)) (node (lf 4093943829) (lf 981901273039798296) (lf 4093943829) (lf 4093943829)) (node (lf 119311441748167) (lf 909804096918732812) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 6936723446222775697420) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 1135007172595253302) (lf 7969822200036403380274) (lf 778263)) (node (lf 9224227824150620029098) (lf 7822203205952626606120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 972882534818578482) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 6936723450620822208532) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033517067) (lf 3408207) (lf 945849385739436068) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 6420223621556246741008) (lf 1062957271447371844) (lf 90068884532267570048622626)) (node (lf 7047012361) (lf 1135002771931004974) (lf 7047012361) (lf 7047012361)) (node (lf 16846266603) (lf 108856349065224) (lf 16846266603) (lf 16846266603))) (node (node (lf 87970662170764) (lf 3506559) (lf 1062970465587003428) (lf 87970662170764)) (node (lf 35737416622121) (lf 1134986279257047056) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 9298239990318203011150) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663525096) (lf 972885277557686280) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537361555) (lf 1134996726765027356) (lf 882806686598234160) (lf 10537361555)) (node (lf 101717107859607) (lf 8855193845887406506012) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 81370236452884) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606910140) (lf 945832893065068556) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4362346525) (lf 117660831105088) (lf 990889780731052082) (lf 4362346525)) (node (lf 4362575901) (lf 8855392010868080934952) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1062930883168043028) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 7453331363877431509012) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 963886881576763476) (lf 8560181064089500958776) (lf 88859811084653856798556166)) (node (lf 516151) (lf 7822239236948668891180) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1044950569250971730) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 97861903990820) (lf 9887652997286160605188)) (node (lf 33538124898341) (lf 9297933711458680799248) (lf 8707908148962381332554) (lf 33538124898341)) (node (lf 99740291233317385788735498) (lf 100063611715638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 891806189405683720) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 927831143100301328) (lf 8707745999584586399782) (lf 1220629)) (node (lf 3959873587) (lf 94566053412888) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 76972189384712) (lf 5704933445) (lf 5704933445)) (node (lf 1024085) (lf 1062964968028782600) (lf 1024085) (lf 1024085))) (node (node (lf 85837127663780156267462668) (lf 94568939716652) (lf 945863679390810160) (lf 85837127663780156267462668)) (node (lf 4362543129) (lf 837755296893321244) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 118760074313764) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 7969876222341210996748) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 909808493958610964) (lf 4630618117)) (node (lf 22542605918217) (lf 1135039060579942512) (lf 8117450201319434911804) (lf 22542605918217)) (node (lf 1663171) (lf 927836089292013612) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 909804095508938760) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3285391) (lf 909830483788398628) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7896044212248988041232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129757137682628) (lf 1080977167783411776) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194347) (lf 846774590507466760) (lf 16175194347) (lf 16175194347))) (node (node (lf 116558702747780) (lf 107214061027352) (lf 7969822195638356869162) (lf 116558702747780)) (node (lf 466995) (lf 116553870213144) (lf 466995) (lf 466995)) (node (lf 119311307415701) (lf 120952655151112) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 76969035464716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939732) (lf 95668451344430) (lf 129749620490288) (lf 8117414157133615939732)) (node (lf 32439015923739) (lf 981870488727535644) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 107758515421232) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 828743699055018004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 828753594659684388) (lf 13356032135)) (node (lf 57727649128457) (lf 6346382602065745772560) (lf 8560280145480326545468) (lf 57727649128457)) (node (lf 1035941177349128326) (lf 7896026214343152943150) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 945837291111350280) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 111056043720740) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813011087502) (lf 7896161339924160348238) (lf 113813011087502) (lf 113813011087502)) (node (lf 62129454063665) (lf 882808885621522440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48932092846089) (lf 819744752848519196) (lf 1044928579018293290) (lf 48932092846089)) (node (lf 11363464596172407341076) (lf 981902372551442456) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 118211661586583) (lf 1044912086343999500) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7231889365801174908940) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 927843788759089210) (lf 7231970451485188653106) (lf 1319055)) (node (lf 1548349) (lf 819747495453573160) (lf 1548349) (lf 1548349)) (node (lf 17248755873) (lf 882808887433527356) (lf 17248755873) (lf 17248755873)) (node (lf 3490065) (lf 6936741465019331723284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624254603) (lf 3539279) (lf 97859890708516) (lf 13624254603)) (node (lf 96218878664843) (lf 7600815242275805528080) (lf 8117540277710028996676) (lf 96218878664843)) (node (lf 7047159877) (lf 8043735274921919152174) (lf 7047159877) (lf 7047159877)) (node (lf 16040943787) (lf 118753161674760) (lf 16040943787) (lf 16040943787))) (node (node (lf 10738606222) (lf 10939293760) (lf 828753594659766310) (lf 10738606222)) (node (lf 62126769446959) (lf 1080949679992307736) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 9298122900026426048596) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896979) (lf 909835981346619400) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550627475) (lf 92369916002344) (lf 945857082320945200) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 6715389547731715719196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1044916484390510612) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060608667254972) (lf 1062926485121531916) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10805813393) (lf 131952334995520) (lf 7231970454783723536440) (lf 10805813393)) (node (lf 68723839311901) (lf 963862687287787560) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 990900776048754758) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7305712375291212873748) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 6936804515414115024916) (lf 286725)) (node (lf 319523) (lf 138546787123235) (lf 8560136028093227171896) (lf 319523)) (node (lf 103916399599773) (lf 1134999473396580392) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3359063) (lf 111055640854564) (lf 13624500363)) (node (lf 129205167022219) (lf 756683910288834576) (lf 8707908145663846449220) (lf 129205167022219)) (node (lf 7047094281) (lf 963865985822670894) (lf 7047094281) (lf 7047094281)) (node (lf 68727060930667) (lf 828753594659684360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570453523) (lf 107212047581200) (lf 6936777503711955402790) (lf 5570453523)) (node (lf 35737416605713) (lf 819747494782369816) (lf 35737416605713) (lf 35737416605713)) (node (lf 133605092909203) (lf 9298239993616737894484) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 1044943972181000200) (lf 16846315699) (lf 16846315699))) (node (node (lf 8043618171440365453450) (lf 783720904101576748) (lf 882808885621522480) (lf 8043618171440365453450)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 101159298072612) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 7305739392490930634764) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3506479) (lf 8560136008302017871892) (lf 1597579)) (node (lf 100616656707719) (lf 1135023665269669972) (lf 1062950674377605176) (lf 100616656707719)) (node (lf 35738222010417) (lf 837764092986343468) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 1062970465587028060) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3162467) (lf 846777889042399268) (lf 11610988683)) (node (lf 59926403964941) (lf 7895990169053459496976) (lf 990910671452045392) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 1080966172667019322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 103358119936008) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 981874338628845584) (lf 828755793683021866) (lf 46731190542357)) (node (lf 133603213631667) (lf 954858784151683096) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385237) (lf 105015708942344) (lf 5973385237) (lf 5973385237)) (node (lf 8121147447) (lf 1062977062656868360) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 837765199141748782) (lf 909835981346619440) (lf 121506572230797)) (node (lf 35737953443865) (lf 85769960554524) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846287716436) (lf 860285396503117862) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658067577) (lf 909804095912099852) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1062930883168305172) (lf 13221601413)) (node (lf 31338833174537) (lf 774698303697911824) (lf 8707755018878469062716) (lf 31338833174537)) (node (lf 14295801989) (lf 9298113870836938735660) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 1062926485121237000) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239495) (lf 3506545) (lf 1044938474622779428) (lf 3154239495)) (node (lf 103365704237196) (lf 981863889644290064) (lf 103365704237196) (lf 103365704237196)) (node (lf 129757137633420) (lf 116556286296128) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 1062947375842476040) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838659591) (lf 116561319460888) (lf 8117414162626811232298) (lf 5838659591)) (node (lf 417813) (lf 954876376337989656) (lf 417813) (lf 417813)) (node (lf 990909030104334484) (lf 666609717040283660) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 891789696731217932) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 837769597188259894) (lf 1044956066809086000) (lf 270359)) (node (lf 103916399648923) (lf 6715389554328785485864) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810589) (lf 129749620613168) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3539273) (lf 1062940778772611108) (lf 2751668233)) (node (lf 127555698237606) (lf 7600761199080276983824) (lf 8117459212916736180292) (lf 127555698237606)) (node (lf 7047012421) (lf 837765196256067630) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 91262015537160) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 3473789) (lf 127550328799268) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 963849493148254224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465169) (lf 8043744299713359953998) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 972880879511109640) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210760) (lf 927848736091652124) (lf 846774590507466800) (lf 84628054252200188107210760)) (node (lf 65424633159703) (lf 131949449314328) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 860285395295158292) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672121417788) (lf 801717702841729036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 102265521111098) (lf 882803388868755506) (lf 1237135)) (node (lf 4094124077) (lf 927833887450071080) (lf 4094124077) (lf 4094124077)) (node (lf 17181638816) (lf 891820484734795844) (lf 17181638816) (lf 17181638816)) (node (lf 3473689) (lf 891794094777827348) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7748461254658811691028) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 954876381639639118) (lf 7748515317645549535288) (lf 1400995)) (node (lf 103916332482716) (lf 7600842279266732589100) (lf 103916332482716) (lf 103916332482716)) (node (lf 8929278100447367282850) (lf 118753631862864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 3490135) (lf 120952453464100) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 6862963493724590800912) (lf 1062958370958999622) (lf 8633913990596238000266)) (node (lf 12101532535098593296392) (lf 1080959576134516782) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 110016824881924623630630956) (lf 91264834125832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 7305739406784581795878) (lf 14161191059)) (node (lf 62126769446953) (lf 92367030124568) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206032956583854226) (lf 9298140915524447191126) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389550165) (lf 115454224498696) (lf 8389550165) (lf 8389550165))) (node (node (lf 51129237020685) (lf 107213926957100) (lf 972880879511109680) (lf 51129237020685)) (node (lf 8120639543) (lf 6715398554930970476572) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 107758515421220) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 7305757406889440149516) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3162419) (lf 7748515297854340235284) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1135024764781297750) (lf 8560262128882793775160) (lf 8486322024707362447522)) (node (lf 96718788228421268019740704) (lf 954857684640202796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 765688905285599240) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537279629) (lf 3342691) (lf 945857082320945188) (lf 10537279629)) (node (lf 33538393350157) (lf 819734301314039824) (lf 1062970465587003472) (lf 33538393350157)) (node (lf 15906611403) (lf 8043735281518988918842) (lf 15906611403) (lf 15906611403)) (node (lf 15906676909) (lf 5369102344) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670547) (lf 107212048367632) (lf 93463857463338) (lf 117108525670547)) (node (lf 1089973376620322978) (lf 1135002771930857496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510599237843) (lf 108858027065352) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638221) (lf 927848737299611694) (lf 1044943972181000240) (lf 103914654638221)) (node (lf 12416630952) (lf 927827293198991388) (lf 12416630952) (lf 12416630952)) (node (lf 14832853205) (lf 105014769352746) (lf 14832853205) (lf 14832853205)) (node (lf 8658034753) (lf 1062926485121794060) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 8117540251321749930004) (lf 4764803079)) (node (lf 26940786647049) (lf 79169132363792) (lf 972880879511273532) (lf 26940786647049)) (node (lf 5839118407) (lf 981879284820557868) (lf 5839118407) (lf 5839118407)) (node (lf 7584161893) (lf 81367081844744) (lf 7584161893) (lf 7584161893))) (node (node (lf 11745239183) (lf 3309943) (lf 972885277557686308) (lf 11745239183)) (node (lf 129754989961356) (lf 7822347307946563190800) (lf 129754989961356) (lf 129754989961356)) (node (lf 100949364644900102929465358) (lf 117655797940288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 909828284765110280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159239) (lf 131952334995480) (lf 7969876238833885413418) (lf 12282159239)) (node (lf 3825508373) (lf 113257751363608) (lf 3825508373) (lf 3825508373)) (node (lf 65426780905495) (lf 105012756086796) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598971) (lf 1044912086343516172) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 954863187500105782) (lf 7231952437086679138354) (lf 221199)) (node (lf 102816351084699) (lf 774711502937882664) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 891817741525762098) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 1062930883167944724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885787659) (lf 3293515) (lf 882798990016725028) (lf 2885787659)) (node (lf 15570763945) (lf 702640714760290320) (lf 972885277557784644) (lf 15570763945)) (node (lf 5436399625) (lf 963865983540789294) (lf 5436399625) (lf 5436399625)) (node (lf 7315742763) (lf 101158828146696) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 1044953867785797668) (lf 82209907429036952849072140)) (node (lf 35737416622125) (lf 9298140877041540218896) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 981897976518230094) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 891820483057057800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 990889780730806320) (lf 3959660571)) (node (lf 101717107957927) (lf 6862945485923151052828) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 891794096455729172) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 891789696731316236) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 113262784528448) (lf 891810588123512882) (lf 1318945)) (node (lf 68723570860077) (lf 1134999473396121640) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 972885278027612228) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 972858889278455828) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 8707691946493453205524) (lf 1335429)) (node (lf 30239724216359) (lf 113260637388878) (lf 8707746009480191049784) (lf 30239724216359)) (node (lf 138551150084252) (lf 783720901215895596) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047258149) (lf 129749620613200) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 846774590507466788) (lf 9887652990688889487364)) (node (lf 33538393350187) (lf 7895981161854204739600) (lf 972888576092667978) (lf 33538393350187)) (node (lf 12175256455500754599946) (lf 954863182198341686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 828755793682972680) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 8707709970787567370278) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 954857684640038936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132995625029) (lf 1135026961187274842) (lf 51132995625029) (lf 51132995625029)) (node (lf 1024121) (lf 129749620490248) (lf 1024121) (lf 1024121))) (node (node (lf 85837127537679366701088780) (lf 981879287706239020) (lf 891820483057057840) (lf 85837127537679366701088780)) (node (lf 66524279136297) (lf 783712105122873372) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820241050) (lf 6375997476) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056439) (lf 8707709956493916209164) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 891794095449096212) (lf 4630585349)) (node (lf 1384489) (lf 1135026963804553306) (lf 7305793462074738245692) (lf 1384489)) (node (lf 680003) (lf 1135001672419377196) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 846753699786227720) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3260781) (lf 1062950674377408548) (lf 11610988677)) (node (lf 59927477723173) (lf 819734305072136208) (lf 8707854110164899299410) (lf 59927477723173)) (node (lf 14832672909) (lf 954876376337989696) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 127550328537096) (lf 7584211023) (lf 7584211023))) (node (node (lf 116558702747794) (lf 92369915805720) (lf 6936777505910978658346) (lf 116558702747794)) (node (lf 4094107699) (lf 1080966172666970136) (lf 4094107699) (lf 4094107699)) (node (lf 117112149942421) (lf 115455096930312) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 7748299120674179547148) (lf 8121032793) (lf 8121032793))) (node (node (lf 121508719730829) (lf 1080959579020197934) (lf 118753162035248) (lf 121508719730829)) (node (lf 12416630952) (lf 9298113862040845713436) (lf 12416630952) (lf 12416630952)) (node (lf 14832853205) (lf 105015306240048) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 8707908114877520871436) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 8707854076080038838292) (lf 13355835527)) (node (lf 57727112224777) (lf 79172890460176) (lf 7969939299124273365052) (lf 57727112224777)) (node (lf 118211393151111) (lf 819750793988456494) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 882786895388639240) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222791) (lf 3473785) (lf 972886377069330468) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 927820696129224720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 131949449314368) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 990893079265738760) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945346069) (lf 138551552344088) (lf 909820588586516522) (lf 48929945346069)) (node (lf 499749) (lf 1080980466318344216) (lf 499749) (lf 499749)) (node (lf 135804250415315) (lf 76972189941772) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 765688905688498188) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 8117396152626348228658) (lf 86441664369572614215221262)) (node (lf 9224227824150620029082) (lf 8855220874082240544808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248788697) (lf 882806688410271800) (lf 17248788697) (lf 17248788697)) (node (lf 3408145) (lf 7231871355800711905300) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597722763) (lf 3440975) (lf 972870983906312228) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 6715371526736136437776) (lf 7969939303522319876164) (lf 90068884478223274941366282)) (node (lf 5973352517) (lf 7822347324439237607470) (lf 5973352517) (lf 5973352517)) (node (lf 15906726091) (lf 111055640756232) (lf 15906726091) (lf 15906726091))) (node (node (lf 87970662170764) (lf 3539327) (lf 1062977062656868388) (lf 87970662170764)) (node (lf 26941189333009) (lf 774704900767711256) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 1135020364117508174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 990899676335603720) (lf 1990771) (lf 1990771))) (node (node (lf 10537361547) (lf 1135014318951071772) (lf 891813885987192880) (lf 10537361547)) (node (lf 135802102669479) (lf 756690507358601244) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 945860935041040404) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 972854491231944716) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214797329) (lf 119857706909760) (lf 1044932977064804402) (lf 2214797329)) (node (lf 8389140541) (lf 954855488033030184) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 108864469598278) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 6789203541226405904404) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 846758099175309332) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 981901277938794580) (lf 7969903268128231079992) (lf 88859811120682653817520134)) (node (lf 516143) (lf 7896026213243641315372) (lf 516143) (lf 516143)) (node (lf 827461) (lf 1062964968028889170) (lf 827461) (lf 827461))) (node (node (lf 86321394720907) (lf 3277149) (lf 972875381952888868) (lf 86321394720907)) (node (lf 24741897609229) (lf 6715398548333900709904) (lf 972892974139195472) (lf 24741897609229)) (node (lf 14698537163) (lf 1135007169977516086) (lf 14698537163) (lf 14698537163)) (node (lf 15906726061) (lf 93463857414152) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944596496403) (lf 927848735286345744) (lf 972868784883367974) (lf 15944596496403)) (node (lf 3959840787) (lf 1135001672419213336) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 81370235961352) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172049240148) (lf 1044953867785797640) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 85837127663781805736230924) (lf 107213927415852) (lf 972885277557686320) (lf 85837127663781805736230924)) (node (lf 8120705081) (lf 8855274910680699322396) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 120959097602084) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 8560172032700990390284) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 945837291111841812) (lf 2483200005)) (node (lf 57727112241189) (lf 138549404860536) (lf 8560172059089269456956) (lf 57727112241189)) (node (lf 1728707) (lf 9298086849239174463532) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 76971182751752) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973579) (lf 3375473) (lf 103359462211620) (lf 1140973579)) (node (lf 103915460059277) (lf 9297996761853464100880) (lf 103915460059277) (lf 103915460059277)) (node (lf 120959836651660) (lf 113257751363648) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 882803388063301640) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 102265520603160) (lf 8560118005998136262698) (lf 1237015)) (node (lf 4094058533) (lf 117653516058648) (lf 4094058533) (lf 4094058533)) (node (lf 121510330671253) (lf 127556167467016) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 801717702841630732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 95665565229102) (lf 990907372917112880) (lf 8117414157133615939724)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810645) (lf 111057050353712) (lf 1810645) (lf 1810645)) (node (lf 3219847) (lf 846758097832935444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751956615) (lf 3342663) (lf 846767993437601828) (lf 891803995751956615)) (node (lf 57728185999369) (lf 6420169578360718196752) (lf 8707908141265799938108) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 972858889278226440) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187857) (lf 3219847) (lf 1062960569982205988) (lf 1187857)) (node (lf 131403384971431) (lf 954842293893496848) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855776895118) (lf 8043735292514105196622) (lf 130855776895118) (lf 130855776895118)) (node (lf 111225898279995991999184976) (lf 891816085010481160) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 84626873552489231146975240) (lf 837759151358033948) (lf 1062942977796210730) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 117655797940248) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 105013292859412) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389501021) (lf 7305676342096147333132) (lf 8389501021) (lf 8389501021))) (node (node (lf 1564833) (lf 954865386523361338) (lf 846774591849726002) (lf 1564833)) (node (lf 4362575931) (lf 819747499211669544) (lf 4362575931) (lf 4362575931)) (node (lf 17181671640) (lf 105015977574460) (lf 17181671640) (lf 17181671640)) (node (lf 3522833) (lf 801722100888240148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476787339) (lf 3293521) (lf 101158828245028) (lf 11476787339)) (node (lf 129204361732267) (lf 7822176171160722800656) (lf 8560262135479863541828) (lf 129204361732267)) (node (lf 5973254153) (lf 8855392014166615818286) (lf 5973254153) (lf 5973254153)) (node (lf 16846250187) (lf 120952453365768) (lf 16846250187) (lf 16846250187))) (node (node (lf 10738606220) (lf 113260637044803) (lf 846767993437683750) (lf 10738606220)) (node (lf 62125695688721) (lf 85769960259608) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 8855419056655101018196) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 108857020432392) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 927833893154439208) (lf 972878680487821360) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 6862963500321660567580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 105014500835364) (lf 8120901657) (lf 8120901657)) (node (lf 1056891) (lf 6789203536828359393292) (lf 1056891) (lf 1056891))) (node (node (lf 1319069) (lf 131948912074816) (lf 7305757431078695960632) (lf 1319069)) (node (lf 4094009373) (lf 8855419032465845207080) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 1044943978019749958) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 801722102901522452) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7231952420594004721684) (lf 548869)) (node (lf 352291) (lf 138549404860480) (lf 8707709980683172020280) (lf 352291)) (node (lf 139100906021037) (lf 6715398563727063498796) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 5369102372) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 9297915697060171284496) (lf 972886377069412422) (lf 6862972516324592599178)) (node (lf 7047159817) (lf 9298122879135705120814) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930661) (lf 882796790993436680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 801731998506172454) (lf 10134659219)) (node (lf 62126769446957) (lf 92363272028184) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929206034056162730178) (lf 1135023662652391508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1062958370958917640) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 819749701120606252) (lf 891816085010481200) (lf 1286173)) (node (lf 4362543159) (lf 8855211860285916020764) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 105015708942372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 828739302619283468) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3522863) (lf 8707709960891962720276) (lf 1335443)) (node (lf 127005875314855) (lf 1135023667417153620) (lf 7969939296925250109496) (lf 127005875314855)) (node (lf 96716463925156082222497824) (lf 7822257251347178405932) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 1062977062656868447) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3228003) (lf 882806686598234148) (lf 86321394720901)) (node (lf 33538393350181) (lf 8855220860888101011472) (lf 1044953867785797712) (lf 33538393350181)) (node (lf 14832722117) (lf 1135009369000771642) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091565) (lf 107756703318024) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677893637) (lf 1080953530431176720) (lf 846770192460939306) (lf 1677893637)) (node (lf 133602945163411) (lf 963865983540641816) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241820741) (lf 107764957872136) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 95668450885678) (lf 108857020432432) (lf 88521223348365)) (node (lf 66524816023593) (lf 1134992876326354972) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567303803656110108) (lf 860288695038050342) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658067569) (lf 972854491232206860) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 7969939277134040809492) (lf 13221666949)) (node (lf 57728185999399) (lf 783705503086870544) (lf 909830484191166524) (lf 57728185999399)) (node (lf 15369543813) (lf 8855401020266358947884) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 81366276538376) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3539313) (lf 1062952873400696868) (lf 5301985295)) (node (lf 129754989961386) (lf 1080943082922835984) (lf 129754989961386) (lf 129754989961386)) (node (lf 1695823) (lf 1135023662652096576) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 846777889042399240) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 117658683621400) (lf 8560136020396645777450) (lf 5838921751)) (node (lf 4094107685) (lf 963883575726948376) (lf 4094107685) (lf 4094107685)) (node (lf 990910679573102740) (lf 105012755988492) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16980599027) (lf 76971182948364) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 100066497396790) (lf 1062970465587003440) (lf 270351)) (node (lf 138001394393267) (lf 774711499179786280) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 860288695843356722) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 972858889278357524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 93461709930532) (lf 79790579942186610048679940)) (node (lf 15570641062) (lf 7822122127965194256400) (lf 8560181070686570725444) (lf 15570641062)) (node (lf 4765294601) (lf 9297996778346138517550) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 93461307228168) (lf 7449976939) (lf 7449976939))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 129749620490276) (lf 82208726765350394861289480)) (node (lf 1071961176664260750) (lf 9298122862643030704144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 990895278289027080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84628054252200188107194376) (lf 954852741669879836) (lf 882803388063301680) (lf 84628054252200188107194376)) (node (lf 93696104730989123407855654) (lf 1135039055815114776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 860288693830090772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067180221) (lf 828739301008605196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564823) (lf 1135009371618508858) (lf 7969876243231931924530) (lf 1564823)) (node (lf 4094124061) (lf 954855485616947240) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 107764957970500) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 909808493555744788) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 7969822183543728963604) (lf 1106053)) (node (lf 1466531) (lf 963883580894396494) (lf 7969876246530466807864) (lf 1466531)) (node (lf 138551150198956) (lf 7822203208151649861676) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 120952655151184) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582149) (lf 3539287) (lf 127550328537124) (lf 24740152582149)) (node (lf 8633913991695749628042) (lf 774698305040252944) (lf 8560262136579375169606) (lf 8633913991695749628042)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 1044926379994693640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 828753596270444582) (lf 12013723795)) (node (lf 62125695639569) (lf 783720896249823256) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206034056095482002) (lf 1135024762164019286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1024115) (lf 118753162035208) (lf 1024115) (lf 1024115))) (node (node (lf 51131384569877) (lf 927836092177694764) (lf 990895278289027120) (lf 51131384569877)) (node (lf 35737953558569) (lf 783712101364776988) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855771) (lf 108864469516324) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 7453331359479384997900) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7969876226739257507860) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8707836081472738623544) (lf 8486285992611741450374)) (node (lf 565315) (lf 963864884029161516) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 76969035268104) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021453) (lf 3211625) (lf 972878680487821348) (lf 11611021453)) (node (lf 59927477755949) (lf 7822239221555506102288) (lf 1062977062656868432) (lf 59927477755949)) (node (lf 14832722061) (lf 8855392020763685584954) (lf 14832722061) (lf 14832722061)) (node (lf 16980484269) (lf 115454224236552) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108525670533) (lf 1134996725959720976) (lf 972870983906361386) (lf 117108525670533)) (node (lf 1089971177395601554) (lf 100059853537304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307530437) (lf 111057050353672) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386137229) (lf 954858784151683107) (lf 1062958370958917680) (lf 103914386137229)) (node (lf 12416630952) (lf 9298086840443081441308) (lf 12416630952) (lf 12416630952)) (node (lf 1810651) (lf 860288695306485802) (lf 1810651) (lf 1810651)) (node (lf 8657969217) (lf 8117513225325939146764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 8560262109091584475156) (lf 2617434119)) (node (lf 57727649128485) (lf 954842291477086224) (lf 990895278289190972) (lf 57727649128485)) (node (lf 5302181895) (lf 1080958476622889004) (lf 5302181895) (lf 5302181895)) (node (lf 8121098345) (lf 801722100888010760) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892722831) (lf 3375481) (lf 1044942872669356068) (lf 13892722831)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 1135024762163740736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 101160438923272) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 10939727896) (lf 8707746001783609655338) (lf 14429642887)) (node (lf 466981) (lf 1135020364117164056) (lf 466981) (lf 466981)) (node (lf 103367511432038939215151126) (lf 846753702135431180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 1062926485121433612) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 981884785264377910) (lf 7305739413381651562546) (lf 778267)) (node (lf 138001260109995) (lf 9297933724652820332584) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 105015306485810) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 747678905225494548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5033271307) (lf 3342667) (lf 891806189405683748) (lf 5033271307)) (node (lf 1400875) (lf 9297861653864642740240) (lf 990899676335702084) (lf 1400875)) (node (lf 7047159879) (lf 1080959575597252654) (lf 7047159879) (lf 7047159879)) (node (lf 7181262891) (lf 103358119837704) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072136) (lf 3408255) (lf 1062968266563715108) (lf 82209907429036952849072136)) (node (lf 26941189365777) (lf 1080943083460100112) (lf 26941189365777) (lf 26941189365777)) (node (lf 50033618231379) (lf 9298140911126400680014) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 107757508788232) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 1044932977064558640) (lf 6107144219)) (node (lf 101717107957911) (lf 756690503600504860) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 909808494965243924) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104127525053) (lf 909804095509233676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830105) (lf 116561319460928) (lf 945853783786258482) (lf 2214830105)) (node (lf 68723570860061) (lf 7822347321140702724136) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 990899676537126980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 990873288056373268) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 7231970434992514236436) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1135020366734786638) (lf 891813886658396216) (lf 88858040197222780681601030)) (node (lf 532543) (lf 9297942734051098345516) (lf 532543) (lf 532543)) (node (lf 893029) (lf 972892974609006674) (lf 893029) (lf 893029))) (node (node (lf 9887652997286160605194) (lf 3539291) (lf 882803388063301668) (lf 9887652997286160605194)) (node (lf 26941055131661) (lf 8855211853688846254096) (lf 1044946171204337738) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 963870381587300406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 846770192460890120) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 89619861864464) (lf 882796791798988838) (lf 14161436819)) (node (lf 91882494649641645356941328) (lf 963864884028997656) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6241820755) (lf 1135039055815180400) (lf 6241820755) (lf 6241820755)) (node (lf 991333) (lf 972892974139195400) (lf 991333) (lf 991333))) (node (node (lf 85837127663781805736280084) (lf 1080958479508570156) (lf 909834881834975280) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 9297942725255005323292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820175514) (lf 115461539381284) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056431) (lf 7305793435686459179020) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 7969885233938512265236) (lf 1409392645)) (node (lf 26940786663461) (lf 131952335061104) (lf 882808886426894396) (lf 26940786663461)) (node (lf 1614019) (lf 8043708252224643252268) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 882782497342062600) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3309933) (lf 882808885621522468) (lf 11611119757)) (node (lf 59926403915789) (lf 9297978747454954586128) (lf 8707908156658962727000) (lf 59926403915789)) (node (lf 15906414733) (lf 963883575726948416) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 129749620228104) (lf 7584210991) (lf 7584210991))) (node (node (lf 116558232961156) (lf 94568939094040) (lf 6936804527508742930474) (lf 116558232961156)) (node (lf 3825623077) (lf 102262634922008) (lf 3825623077) (lf 3825623077)) (node (lf 121510599237829) (lf 118760074313736) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121032761) (lf 8117234002149041668108) (lf 8121032761) (lf 8121032761))) (node (node (lf 6936696433977169445004) (lf 1080971124630487086) (lf 120952453726256) (lf 6936696433977169445004)) (node (lf 1515688) (lf 8043744272225569259548) (lf 1515688) (lf 1515688)) (node (lf 16980353243) (lf 105015708942384) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 81367081975828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 8707908119275567382548) (lf 11208417415)) (node (lf 31339370061833) (lf 1134986279256260624) (lf 8560262131081817030716) (lf 31339370061833)) (node (lf 1035945575865442498) (lf 7600878309163263246382) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 891794094777597960) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706439) (lf 3506553) (lf 1044943972181000228) (lf 13892706439)) (node (lf 91277957943850287122137102) (lf 9298086833846011674640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1135039055815114816) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186161) (lf 1044936275599491080) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143619751945) (lf 774708756574732316) (lf 972870983906623530) (lf 18143619751945)) (node (lf 499733) (lf 116556286296088) (lf 499733) (lf 499733)) (node (lf 119311441748119) (lf 945832893937762316) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 6789167508031340363788) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 102265520652346) (lf 8560118010396182773810) (lf 1319067)) (node (lf 9224227824150619963546) (lf 783718702192640040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832836769) (lf 101161445752888) (lf 14832836769) (lf 14832836769)) (node (lf 3440913) (lf 747678907372978196) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 1044928579017981988) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 6862945479326081286160) (lf 8117513256112264724548) (lf 90068884532266470469812234)) (node (lf 7047094341) (lf 927837188803641390) (lf 7047094341) (lf 7047094341)) (node (lf 15906726059) (lf 5369004040) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 89619861889040) (lf 6936741474914936373286) (lf 9731948684)) (node (lf 62125695688745) (lf 783712100156669976) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 8043744303011894837332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 942163) (lf 1044942872669356040) (lf 942163) (lf 942163))) (node (node (lf 12550643867) (lf 783718705078321192) (lf 909828284765110320) (lf 12550643867)) (node (lf 100617327796375) (lf 9297915703657241051164) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 945837291984273428) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513899808129212) (lf 990868890009862156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 119859854393408) (lf 1062947375842721842) (lf 4362346521)) (node (lf 35738221912093) (lf 9298113868637915480104) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 108858027147334) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 6936777493816350752788) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 7748479269057321205780) (lf 1597575)) (node (lf 100617059377319) (lf 1080980466318344227) (lf 945857082321141816) (lf 100617059377319)) (node (lf 1564859) (lf 8855256905078282829868) (lf 1564859) (lf 1564859)) (node (lf 827429) (lf 990910671653404760) (lf 827429) (lf 827429))) (node (node (lf 9731940491) (lf 3293533) (lf 990889780730806308) (lf 9731940491)) (node (lf 59926403964965) (lf 783705504295010320) (lf 990907372917112912) (lf 59926403964965)) (node (lf 15772278987) (lf 1080963974181027894) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 1062942977795899400) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677893651) (lf 954852740864573456) (lf 1044926379995037734) (lf 1677893651)) (node (lf 7718002739) (lf 819750793317302296) (lf 7718002739) (lf 7718002739)) (node (lf 5704933397) (lf 12818087944) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 1062968266563715080) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1135001675037114412) (lf 990899676335603760) (lf 86322065875085)) (node (lf 3825541145) (lf 9297996768450533867548) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 127556167467044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 8707745985290935238668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 972858889278717972) (lf 4630683653)) (node (lf 31339370061863) (lf 138551552344184) (lf 8707746011679214305340) (lf 31339370061863)) (node (lf 1613893) (lf 8043735273822407524396) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 972854491231649800) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973575) (lf 3408241) (lf 945859281344233508) (lf 1140973575)) (node (lf 130304812884139) (lf 927820693310537744) (lf 130304812884139) (lf 130304812884139)) (node (lf 129755929673868) (lf 1135020364117164096) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 97861903990792) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910023) (lf 10939269144) (lf 7231970447087142141994) (lf 1677910023)) (node (lf 499763) (lf 131948912050200) (lf 499763) (lf 499763)) (node (lf 990910679573217476) (lf 127550328922120) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 828739301008506892) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 107214061633582) (lf 990910671452045360) (lf 8117414155484147122316)) (node (lf 94905178124558541550665754) (lf 1080949680529866780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 6375997488) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 882786895388770324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1677795335) (lf 3375433) (lf 891803990382395428) (lf 1677795335)) (node (lf 89464347826477860678582280) (lf 6715317483540607893520) (lf 891820483728162884) (lf 89464347826477860678582280)) (node (lf 8486466157489704943750) (lf 819750797746552878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 990873288056143880) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175837705) (lf 3375485) (lf 115454224498724) (lf 26939175837705)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855776862350) (lf 8855392031758801862734) (lf 130855776862350) (lf 130855776862350)) (node (lf 111225898279995991999184944) (lf 909830483788398600) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84628054144109948558278664) (lf 89620667170844) (lf 8707836073776157229098) (lf 84628054144109948558278664)) (node (lf 31339772796967) (lf 1135024762163740696) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068102) (lf 860278798225293332) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389500989) (lf 765688907835981836) (lf 8389500989) (lf 8389500989))) (node (node (lf 1269911) (lf 963872585778118714) (lf 7969840214434912895026) (lf 1269911)) (node (lf 35738222026797) (lf 7822257249148155150376) (lf 35738222026797) (lf 35738222026797)) (node (lf 14765719712) (lf 103360469008444) (lf 14765719712) (lf 14765719712)) (node (lf 3375385) (lf 828743699055116308) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624270987) (lf 3162451) (lf 103358119936036) (lf 13624270987)) (node (lf 129205167038635) (lf 7895963147455695224848) (lf 8707836088069808390212) (lf 129205167038635)) (node (lf 7046995977) (lf 954858786567913518) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 127550328438792) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 117658683621443) (lf 891803990382477350) (lf 1204243)) (node (lf 35737416605737) (lf 1134992876326060056) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211795902611) (lf 981901275053113428) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 945864778902454280) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627467) (lf 963862690173468712) (lf 990893079265738800) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 774704902110019612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 105014769303588) (lf 14564384981) (lf 14564384981)) (node (lf 1056879) (lf 801717704855011340) (lf 1056879) (lf 1056879))) (node (node (lf 1319057) (lf 131954482479168) (lf 846777890384609336) (lf 1319057)) (node (lf 8389107757) (lf 981877085797302312) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1044943972181205062) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7969795161945964691476) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf529c8c43d0a151f2645087c8a71f10e431d845aa617082c31e822c903f1b8c985881ea71b030416b538b83f610242e6938887af107c1eb538982ee06f29c3c681010a0a329c2c1fb015603e2174c42305d14e0e17293818d921b14306537f840e01b413b4c4d989a2eec0488aeaa6fb4df475180e11ecd4df607180e51c654dee01d9376a6f3081c0398276a6ef18642204859914221629bac5c50bc53c6678c851b1de94dce294851f1e314dc62fd85fd0eb1489e3239226a6df04ac0cb536d819e13729b5c6b7083a0bf406082d4917f238447188bea6d31adc34486e0a6cb1ea4214535780da4d62457c617115d4d4e31190d0a69b420436c90caa69707fc915482d80e609d207ec8db105903de07e81db01ed4cfe17b830d153d4cf630f861721a14cee30b861d24e54ce608b850e86d3106c1b453378872015406c845ea66b0db4913532d80564bcc193837ea6574bd4015817303d54ca6476881ea5d307740f480f49f9f3edc11d8fce8fdb238c3f6522f8e921d1c306522b819a03ea880d087220208ec756422f841608ba913c20b25d148760b785888ef703643bd513b8e9e14042ca4f898e8a05c41df48b3883e1d5435d87a0902717042f047c7883e1d5c3d041c18e0e045c19741bf837e075c0e047c18bde4d5c34947b98d821bba346c5f50bf2183c346922d0c4642bc91782030f8e48ac1aa92011f124d341a1932923a6214c42a83310f721f041dc83c3102622cc89d866d04e61a3c17b917c9f131a3491690af0c464cfa3e3c8070f8e216490e8f892401487640387c710b2200c3e088b30d1a48b4312920f085e42bc0208623245e183c3af82b508821a4c913866b24393e26346922d0c4a483c311922f266a3e2421790af0082183c9928441201e144402181af269604e2994c68d245a18949078623245e4cd47c4842f215e0104307835906aa0d0c807920123a6042c02181af02721444220522b8d1a48b4312920f215e0104311922f0c1e17e42f9821105220a7c99593388d1b3b4c857825526ca4cdc90e860f2676189c917866b267a084440187c1116648ac994868ca4573b4c857825526ca183c99d8627245e4cf410888030f821f3499b921d0eba48ac9a9806f265a02529b3c043035e04c29b2c033215d4d8e3d88770a66f3b4c3079337241e189c857922f04aa129c255922b1f1248843ae82b70da608449b0c69126bf4d04401532f910a23b43ef52278a56149c28d900f2456489c086932ea6bb0954108535b8eba1a4a9acc02f01c20252997c5f70bea144428d932ea6af22c446d88a4a6ab1b543475353896a3e229a8c2b70da64d3e335868ea69b0d641a1900f0216474a9a5c42f264a1104807851b021a489a9a4c66d054a1a3a9a3c0b9033e069c0f55345879207aa9a1c8552683232c4595339856a0d0c99c913aa67f48bc99ec2ab22f94cee99b920ea6730a3490083c323a54cde23b9220a66b42bc15b80390406183c2fc85f5085e4ccc1ac91d3201e0d54085833124020ee41e1913b00da19b413b88130f72214c45884410e361a4a999c343215d4cc6399815106fd4cbe913858b0a19219e43388db10a54cb606f917ca6570a7c15b913b00f23e22994c6d522f94c9e43388db0ffd4c9630e803f0a561102991c6e70dca1e82990c7050eae0cc298fc73302a2158a98ec86711b61f2a98dc18d01354c660a18723262f059498ac73d26271f9c45188d6a6231afc377530f8d820ba2722c41b02821c941b5873d106223b4467413b8e96165209ac13b002604d2379c6f305560aa472246f39c560ac4740469580f202e21b9c63d04c20dcc02b82308d231a542f486908ddb1bb43c886f2a61b19ac34953038212041c0f5477b8d961372173c42305cd1de63bc878d0ef5001e003800126054bf697e8812a61723b445e530991b6219a983c4b721cd4c1646d8812800b0014000866d04e922be3af8692910702e401081308f871f0c44147bd8f7a22ba981c66b092d21b64368816a6031a4c97fc86725fb236c458480d91ba2032171c42305c521b63e3886c902b203446e8814a5f714ec22452f99e8618947a6480b91b6202a224c43708914bde086853102711f6646187d8a5eb052c0a7802aa5e705340a4802aa5e31d2c977c1790b294bb606082f901dd4bae37786230de14ba602d8230a5cf127426e52e5907223b446f442b882e10aa5eec10b065d0e261c4839d070e0e645ee4389a5ca326c1c48beaa5cb0e341d08bda96672ccc97283a3071a2cba972cb3319360e2c5a04b33873a0e1c1cd8b32a5c73d8c7aa82b722653d8e15582a905263d8a970cf3b21220a9483352dfa1de422c1588f4aa5bb0f9465152db8db61b6491952d983b2077c0de401f8416007c2ff8232a5af076c0f081bca5ab0db41d8421184060842966c20b0bfa0c9411952c7a5a24b1c96652d186964b42967c34b259d4b1e19d834f212926de4db89ff12320bf44d449b7a58e26dc17c8928a5a741fc1a19164a59b4b34968c33f06aa424a967c35520f94b36852834323954b2e96586d90da64642965d1930db64972964c39b073a2542963c2fb06222442962c7932587014c02b81eaa5830bec1888aa8a57f010c09c4f27a57a4afc01780331e4d4afe95e8e47007238a295ec031006e00f471542a385720abc1518f54a5770a8c15782b520cd) (ReplayFast.packedGroup 6 0x1f8c3eb543f8612030413880ed26d64ca43e954058f665012a1ec42927b20592a1dd2f3070150e606384cea86f1d5c2cc416b82d6065aa1ac2c301ed50ce22694318e4e051c2a8542f8d521bb2a16c0c3099e11cc371542b9e8e3d7c1498f70a8530be4060942788564f8407654238ea2508aa12c0cb01f5508e0bd832907b1507e35b82fb283d508613c82e6a83f4f9c46386e0a83b22443f5541b8306165aa0cc0af01ed505e25284bea82b1d94474c7f311d1504e0ff80cf01f5504615b8f5ea81f05c43a283c0a81b3d8415b915e8fdf06643f780eca81705c42c45409851e0b229c2c0cd2709501e35f80cf262203e425884dca80b07fc9ff54038c7a08baa00c14302c94ffe2e185e2a7fb18ec26c53fb82f2165a9fcc6b509994fde0f080f4a7eb05bc2d087410b114fce9af8692a7ab1d0c47986b704e222f4994883927aa0b529f8c0cf015a03e29bac1fd26e94fbe24e93ed83061d5c2cb53eb824a065a9f4c79b0ac94f9e0f993e58f5e10aa9f1c5cd27ad4f863ed884ca7bf03349e053d1819e4f429eec8c10dc5231e42788c6a7b707fc2f153d98fce21329ebc1fd0bc51236226848ca7ab07341e053c982de1d0427785868fbb1f7407753c18d820b9a9d8c6cb05cd4e6e312863b0cbd1fbe3ec87eea72f1f0c42b538d8e82161a45fc8bf0ec94e0e124908e903302b40dc47fd90321ff29bbc53902691fee00687faa6d3188c32e48ab83aa22aa9b2c0ed0dc21f763ee88c68dd31afc374535b818603ba9abc61d21014d1e35487b8a67f1b04172532d822e1c1c198531b801e006c09c53198c2e1d92170c42305c14bb60219346a43b10849964e4588464e0a47ac575263123ce3d3936891e300dc98d48ef872e3912476c61726b523ae20f93c891c70bfc9e048e18b9e4ec246ec2b5272d236e20e938c91a7108c9cd48cb861e4cfa461c41726c9228e2179376905b19bc41648a1854a4d5a44ac5cf243910b620b842c85ab107416a4273840e09ca13bc20704ed09d61038274893710cc24d485183f24bb21b5c41b06d50876102821c8433081410c421b840a086a10bc205042d0b5e20e82d6892f10cc24b436788360d9a16cc41d05b10c8610483208853105c2144427882e109a220c42f088113d621a84f488a310c422844f1886a13c227cc43509f113ce21a84f28b13173c2c444cd8ba613323fbc8510fed213e428884e906f214441b482790a2209a3f4c8510fd11f7642887dc83ab228c0ea47f191461fc243cc8a310f1218e45188948fb7228c3ed48439146218a3f3c8a30fcd202642188088fa3210c3e8400d9142003244fc8a1113d21f6450887c8f9f22843e748c19186230243bc8c310ed218646188609047230c411481d91862072417c8d3105d222646988889193238c470489391c6224a41dc8e3107522a647688a88f8b23b43e2489191da2242442c8ed110921c64768870907323b441c483191da20c245dc8bb1191227645d889c9137232c44d4869919621a2415c8cb10551f3646587cc9053237441448a591b622923dbc8db0f6d21fe46d887e8f1723c43c548cd91ea1e2a456c8ef0f1522ae479878a915323ac3c54729919a1ca22f7c8a90bdd229e45385ee914b22942f747fd915a17ba3fdc8ab0bdd07563fd81d48ff31fe40ea47f78ffa07523fac7f703a91f163fa81d4801b1f1400647bf8f7e00323ddc7bb00191ede3db800c877f10641df43c188320f022c3c5cf0b0d153e2e8854e8aa317442a844d18ba61342265c5d30995133e2e984ce892b10cc24a449988661262249c433092513de21a84f6a75f107c9d753a1841a4e829c9c41f27254e2e056938aa73f10f49cf53538c4a4d4a99ac64726694de63379378a6731c1c99c5325885e4c92409c1fd10254c8610793209f1310647c4530f88464c3a9e9c62525f54bc62dd92f085cb108c1724287841a0a1a145c20d05150a261068288894b10ec2524bdd841e2f721bec42106f90e062108380870710841c14507887a141a1ecc41f07b10f4e20f83d287a3107c1e84231841608c2116c20b045908ce1058232851b0834146432b841e0caa197c20f065d143e21e850e8a1310f4284445d887211721bdc42106f50dfe210837e8667083c199432d841e0cb2198c20f06610a3e106828e88bf10e422f445b8872116a22bc43908ad116621c84588a1b10f428653d18d7e4b9a9c3c20d270d070610781c0a6631084998437384160dca9e7c0fb00a608ba3f1c8d30fc54f3608681389023234c408488d91462232419c8d310654f2e36086eaa79309e41e853c78d2e1a7c30642e18f420b840f553c581aa034401553c39fde463c0c58f76a7830c041818ac6a05f40bc28985250a4640b2817d3c10a3e146c81753c1a08e14ac93a450b887a142a9dfc423019a4c3a9dec1f307c205b40cb53bb8a3e49da9dcc52b0a3e49e29dbc6230cbd1fce42887f2a76b065c15c8194a7674ecc538830715054ece182831117954ec60b8874509de161a9d7c74d07a54eb631e865ea7571af435d860c91a3234c46853a98c7a19729d3c78f0f2a1dc2285c7070a154e960ba80a1036d4e8e3d886a70ee5142e08b850aa74310ec340860c87ab107c1ea4819908620629cfc10d0a194e7632286410f414e6e13c83d2a7330bf46385397855e0ae479d5395887a043428553938e9a)) (q (ReplayFast.packedGroup 6 0x34de1a695a09a4f357cac38d371b5e56946934dafab3e187c2108d5f08464c2c11a82610066378c108834f1b5e36da6f1d59f006634dc30f8d5f0842108c31e82330036003c40388591bc6568c2204de39abe561c6f38de29a6f357c21084230c7a08cc00793d31bea357cac38d2b1a6e11a46984df59abe1084211863d0466003c9e995871c1637e42418df49c1711b42388e0aab3f357c21084230c7a08cc00795871b1e347cacf8d8b27a611c46cd55a987222a2aad3c46708f237d2ad2cd2b08c234c2ad1c511026d379e2368de6ab430cdcacb8d64ab3f119c68f5583859a0b1433b828e9b5f0a4414995831b5d4de633787fd26f1560e20f842108460a24ac18286ab3b2f0c17c8bc6911721dc44547bd836604ca32ac7bd0ca94c4e9898160ab370c4417e8c6aab33003c00d81369b930d0c6e45597883e10842119595865a0cac2fe801b0465564e03c828eab2301b404a558f8d020214147558d8cda2292ac5c66f092d562652483931499561e21084232b0b191c02d8232ab0717ec00c8232ab031ffc403880326121f3c9a08497012a139c347557780de55daabfc0730cde1262abec06f013155ee42c8440aaf320d43f38160aaef201c3e78098aaeb107c2109573822e1c1c1995571808e4f4aab7ccd5072e32626bec41f084651526afcd5f1af94d563089354aadb01b404c4da7804204da6d2c7cd1005357e6af8da5066e369cab5c421076155a63128448aacf01e4143556590021ef440193410c2a0aac36a868f0bd61952ab1c553272955862a9955f8c761172aaec6fd020a13d2aadc10d026d357e20f842129c20d646af5559808e1122aabc421075955561fa88c2aaa720c442255518f5e07e418894268a0b17f422d8504aa9f083410582e48a0b14142b354758e0a51d2aa6c7430ec9552e8058359215552fe01593c5297d55260f88198aa8f1ed49ed427d85ce0ba413e82230c1955160ff95438f6a1792a3cc0c728f1550605681fb037954fe0c187570b2954f606480cb00554ffe3d993fea7c34f84216553b8b861ecc35784070eed54e63988382aa6f07f42f055358b7a1782a99c727028e0daaa2dc40304e2516aa98d1c91e4a093487a552f84a2423aa0ac3ef282954b6a96952f216609348c0552f84b6095483e552d9d463b5c1278e6caa570e5c0a0872506d53de67bc82b70562423a7bccf7905563d32a94d5291ece0aac79f5529856e0ac483e4fb5a1ea47241548fb4aa4f193c60252dfa5be549c15b82ab1ee9549e8e182a91f6504560a885668223045408881eaaa4b07dc1fa87a9073610a2a91c41f02ee07aaa90c5b30bc5547e0bb83d699e3547c27284e919e1547e57784e315a954763c687510eaa4bac306548b80c2522aa22c5cb288a538c015551b815a03daa8cc6cb01b2137aa8bc29d1b01545683f8f69053a449aa89c3df2a2309c4a07550f83524c0aa86d4e1258d542e1e09507085554261e095079076211aa05c079103b19dc145481b8e8a502a15dc27107be0aec40d881d2652212c16a877f0855541620586af2a0702dc166550183f24dac3d79329108a10b2331c16f0b3e4dba330c6610be2198aa7fc0d504520ba23fcc7f901d953f627d8562a9f71fd43f1815ca9f3012c10e54d38d96534aa7bc2e303ca0e0aa7ac06102c953ce33f828ca9e3048c0f78196a9df1d043b254ed82ca53ae3f38834a9d30b8c14092f2a9cf0c8c9e254e5816e10149c441738b9605cc09694e3037602dc20754e382e604b40dc54e182160caaa6fc1510ac9537606180c118ed536e2878544a9b3018475b548990e22214a4484cea9af4f1417454d5887a10ec2c954d381b20ba2a68c77b270e4ec2a67c71b1989532600d8130a8931274a6453658f4e07c4344809126c921d6a248874a99b1fdc43d54cb828e1c9c45554c98f1a1e442cb81e109b9531e38d8c7ea98b1e3c3c894b8a98723a40cc541582da1d0ca0a8198a883510407454c1808602e2a5fc27b05cd52f61e0858910c62102a5dc0890591204610f82e505c61e6c40854b9843e0ba4408c1e50701097e408825ea96f191c02d845ca96b09e49d8c0d9276105ae3e8885a824304840b554b3895a1bbaa58c1fd28ad51de20f9476a95f12749b654ad83c203eaa55c64308b952a635386eea94f042c09b52d78b8a4b5aa52c28b050e1a04a0d54a38b9204d2a50c4b90bc5527e215949d8332526e3f8884ca933462c8dd82b5210d525e8c58f710566421aa4ac5c527114d1e3da9346a9271ec435387b8a8431e5ca105491814e4caaa2cc16d28b1523e0b98175005551661f79458a91b02bc166548b82820592a44c7870aa11fe63ec87f8a90f224c439548582e604b40dd54838d2652063e888b8a8ff21c4266547d84e2449aa3dc72b0f4151e635c84cca8ef1d441ea94758e021e82a39c6b905a951c623d9184a8df1e44174545f82ee517aa36c74b0b621ddaa35c3fb0f5210aaa34c0c105f203b2a33c6a90599519613c878d0f220f5c0f09420a8c7170c3bb546184f20b1aa2fc279284251763cb83d6a8b705b4a2cc7430781515e3da85e2a8ab19dc1444f5f85523d7aa29c7a9289d51463da9374a89f10aca26c7651192211aa25c21f070207949875449911215429f1c7b327c5511e03080eea88b02cc09781b8a87f0244a1f544385c60ba4362828ca883) (ReplayFast.packedGroup 6 0x90c9d98c0316e61684a0d8bfcac832fb42018b6eac7f193c5e6563d861630c2a31d0bd28c60abc87354638f2e1e44a3190e70daa42f4b1dcc5107ea30c2b1cc2dd045e006414555c7a1ce0abc85e55658f2e1e44a3153b3815a4ecc5f48a7906122f1aa16c4e928594de62199378a97f553ca5f427da70209f215dc2ed057554763cb951ca84f07e4a13521d8c1248729a8c61b26a1527e30b95c6a91715c4a4f4d91805e36427dac24f2ac93de67bc8fb4a85307d4a45541f8f5e507a9eac3ed27a9357e0fc94288a3300e46af43398a320ce2b16c03b088154061889500a8bf1014a2f546983f251a29e4c59f279123ce17888f2ac170a94b165563829a582a9aec03326b935960208d64aa7714c4ab155218e9a54eaa35c1fd2a414dee0f9946a885f10bc9bd482d840e20b2a05c2c1281558de8ad82d1223d58d61538293228558ce07180e51c5558c620a817707b158bea96824b04b239fab16c06d2c5719b413a5629a60604e2a6fc73329bd589e31b86390f4158963928368ac4701e403a82e6ac4312dc07b561f83fa177a81bce5d08da40dab0ec79b0f2e1c249d5561b894a12eab0cc5ff0bee196ab09c74f2c25585e02c8458a4c7585c23c846d24c5585e78084611de558560ef81d90371584e0bc85030b721652282c01b0296141233cc6790949584631f845aac1f1e7c3cd814f0aca583602a81eaac1708941c0552f84ae0974a975609818e1ae42685605ac0a581eb0380e101ca3dd2b03ce3f01c63ac2b02d1b525173c3c06f8fa6a4cf07ec06581eaa0a7149c29590529e0b5814782928b08e6499a782d6051e0a3bbc2358ef6ac0b581c945960524cd581e7828eecac0b4a2c242925e903f19b440f5603a1ca11b486b5267a4ce49c2945c47925155806317821aabff0d647fec3431ff93fee1a183591ff540061a1835920014a2e23f84672515499e242846d24cd3c167828f1308ca3bf2782c47708c23c12afed475066157ee06781eaabf307dc0b04949928e252430655f783e607e40fb8a408b5316a4afac89b110157ceaf9812b02462ceaaf9caf902522e82a16c6b50186213442587db10f22304a1680eeabe341041ac90e28d871b0c30655ef8b5e1274af6d4490bc6075c0ed85970f2e1372af5c6890f4e1b82af4c0c309ce1ad426755e780f20a32af2c7910f2e1dc207cc1ff01f14fc60fd93f08673040419c55e3835e01e415e94c0abc3221446755df821604e2aeec00f0891576e0d794c0abb3006c19755d780f20a2aaeac2cf0431574e0d792beaba306cc09a558d840e1844ac655cf865e0f62ae6c39b2b970584ae4d3d90851571e3ae871cab8b1c6468255c3804204e2ae0c6a5082956fe0858130ab7b00e430a82a9049e08429aec61526b956ee30a8210ab7319dc14654cda99a1332adbc0472b6b189c22455b38cee1ac2ad8c585020956be0858330ab5b0a94ab6816b11451efe3df8869092d56ae00985f5089134f61528d3cab4b021434084a4ab47006405c55a18786103aacfc3c30819565e35787709b5f01046d7558787060ec2ac0c0470a7604daa39c0c728e51fee08086f70ff555ee9ee842c8f9b1f343df53dda7ba212aabac2d104354ce621e9338a93f1c8c0a187ad075210b442487e3111223440b2944f8aa211cc39e53f78eae060c1eb53d38f521d04a2753018cd635d630c8d74a5e3075c9fb4e1186da4b341974e0b80a2086a406c63d101937f66fe8343068a391a6fece4f06b239aa6fcc06f0cd656026cec6771b3937d61e193869bcf0f0c1b6832a9b3b0f0c1464d97851617ec1174d9181c2026a6c4c06f0129125e037866b092d20361b682308f7720343dd4d8786da0cba08ac7330229360e037866b2602125a6b2c039006638da407c21b062a20ac4074d61a72e11026aec23704211bf602086210881147619a851d0df9351ea3587c51089350e0f9949e8dfb0d0c1ac8d64820b041437e84f6995b19b4349435f909e236219ac51d066a55ac6c343398b0a13da19acd831a8e0ce46ae8d1f06be107c2108423066a36240d7840d057a35fc6c082d118aa0e7462f43398672360a28ecd431ac2351caba8d8b083e1084211832b29c20cb40108d5d0c060a3c6bf8de70a3a104420781b5058637d46ce875d1b4514766cb8d8b1aba14743cc841f0f26108c3ad8df5081a06d49788d9d0a8a1dc42588d910b0a32b463d8271187d37d614882c31b4619b46f1cde3116e1a4a6f3cd5d06ae36226cfc80b043535866a1861d1b15350e30f8d9f1b9e35841ac8d429ac30d646b04dcd8cda1a3a6bac44126861a3a6b0c41f08420cb4aba8d750a36358c3018dcd1ac2010468f8237052636ba6f1c859264936be6d782109b9f107c21094e09b9b107c21195929b8f084c1314dafaaf6201a6cfc41f084253846b4c3591ad1357e15b82109a7b19b44764d1f9a7a357cac38d1f2b2e37326b3d35f0d1d347e68f846b1abe34f4acb8dce9a6f34dc3ff4d3d8686359a68fcd1f1a7a347c6af95871bfa11b47084d9380de125a40fc06d0ffe201c40193050f9e4d0413a809526b21a3c34986b701be1e9c40f88da9b1f0bbc1828c6e9acf347c6cf8d5f2b0e363c2358d928f971f2c69bd309092d349e17e83111645347e6af95871a4e363c68f846d1b25349e6938d5f0842108c98582612b2e34dc6b383411b8d))) (q (q (ReplayFast.packedGroup 6 0xac47a156bf85624362b32d66511c60c1c1848a78ad5f033407c56ada1ce0ac47a356a78c4a17cc07b95d72d965b14b5684792d1f0a6483656558b6e1dc2b19d6332caa120c23a8e70acab432c23e8e76ac6739ec870847921990c0eb19830705e20c0c5e8564b83060f62546d679151958ceb578be905da2f529a6c05b045d4be673282431cfd2a36b418a8d25f258ca99bc6cb2d7e4cda97cd34d2d4e198413086250c9617c46c786cb2c965954158938f266e003cb4786f325be11f497c5633951a5a0c9a696a72c665b3c5778a532da215f473d848521d958ce54696830be65b3c13396332da317ccb638266ac670394b1982dd2d955b3e9a69664ad9b43bc14c9074a69b5a9c9a6809aa62b1c9498a94289e9f41e414b8f4eac6758cc07295d72d973a0414c8e66ad930ac414c8f38ad8f439cb6282b105ba575c7a356a38f5a07dcb5156c5a1ce0a6483856a78f225a9c9ba93ff08295b0e0fb835f86be10a2b52ce772d4a432a1afc35f0e795b0618284e51975590eb21829920ee41c42428e66ad7f4e3c007968ead7b1e5c3c8966eab8b1c54ae256a783fa175cb53569983c25a64171560f80b2156422e54e9878a0cc2a73c45d1e094d169a281e529d14d163cf879b03d6539c1c14d8f9b1e2b1c1768aa6a66f583c9a29336ad5f0bfc1758c6eaccb59944718a82a66f1b2c3cf845f266e0064b5756b78daa49ca82bd0572d6d5aee3cb87912d015ae695386d52551583e365960ea68b1b2c3cf85592c22006406a9344a0a7414c81950578db61b6482b56b7a08a1b5482156b5a14e11e485556919e8e037c73b55a3801e568ab41d6912d06313ab59c33b21355a4eb498c21070e30cab50d0a72d4239b2b39c0432ce55ac69a188a2ad5f01649a2d443268a0b8ab56d3532d573a04b54c47921cd583eb08845700320354b07944307920b8a40ac81504355a46b3c9690ad4f579420a534d8c4a592c36c934cacab5a9cb2a8e7108c639cab2ac47108fa43229a6ce77269a11f4870564ba6a65954740409bac96026c87a564b8daa592ab48d6912b9d590e87a96431d015a9e73d90cd08ce4352b52c46721a51236226848d0aa2217e442885ead4754acaa98428ad43119c854569f85f63052b3cc1ff0be617c49a59678ad3b00c4738569b83fe1792b4cc3c90102510ab4bc065178d5a0e3cb87912d055a564278428ad270e341ce8c18ad231e5c3c887190e2a59f4b37966aad1f076c0d6869505c55a362268550ad172c4c1888a4497875a2c17d830d17855a2e5e382f718155a260b096878396064ab42c65317955a0e38c8715188259bc62856818b861dc2b3fc48502c959f65498311185959ee0f280f2acf303ec06786cca42b485423f8ed8ab9f30cc832c31115310b863cb87912cda087c16e82e10ee206d405c840d004201dcae742e185ba1e5c3c8879b081e10540bb81ad20ca0b82b3bcfad01be3c52b3acc450e2a310ab39c1af110559c601080b8acdf17243b85065a0ca0f62b36d66d05fa0bec547566d98160c44544566b986a595e1888a9a97fb11e47374a8d97fa595c546566987462c4ab30c1291705595e3cb87910ee6598415796570ebe3142b2bc7970f221dccb30875f2cad599e392873cacaf0abcb2b409b8db2439204bc09b0002025ab30d66121895996182830117d15986312965fa16e39bcb2ec4792179596eb2d8a8f061a29c2b2dc30f06222f1ab2cc47924a1595e61a82fb06220fccb2c8a9b28c62e2ab23c715189d2a368638a8d069642d2604c3ab16252a3686387970f221dcc5468c09060e591a604d0c72c8e431cb1c83092cbd2a3686387970f221dccb308a8d18a21d8438d83fb21e631042e58b86951b2ff486387970f221dccb2b90f50bea5984130879f05f60c44546965b05be3024b3283f507e60d5c19f8b8b1f9a597485156658f2e1e443b98c28acb717cc2f886cd05162a2460b80cf00f20fec07981fb16f1302654d8a990ec20fec38990f314b617045494a8d951a547cb2d8b7907f6305a546ca8d2cc6305c1f18c08acc703341714a8d95360f8c5465661986a1c54619565f87fe2b2c1fe80ad174d59760bb81fb17ba0dbc0f5565b87ae0784171565987ea305ab2bcbfd0cc243d2b2ac47d21dd5946b289653873a0e6c5b2565199aa0e8c59f564f99ae1c5466a564d97d230041d48b0aac971b6c873564985ba1b32614d64907ea0f746145649984a0fa461a563f98660e6c58d563bac7e2f2aa31c0cd03f603ea9d9c71b0e32314a832c10f065d2ff62fa85f30f2e1e44a3186db17fa41949d99639055e0a64835807905161b2c23b90b7088612d42558773218642ec3ae8d0519e614842948517099243047de90bf2a7642e29d9c6db0f2e1e44b1d93b2a837033c07c53b38db6506c9d950658c9617cc8639065052a58e483c807905160b7413350658db61e5c3c890652c77110c3b98c412acb1c6c628506588ee43425fed46320ca2ff415786db28375594b1d4bfd8be6506c9d99639096a12ac5fe541b8db62f2c12d8e6ea76711dc85b50658db6431cb2482952c7241e4a0d906504864ecc1fe8b72ac932f2c12d8e80ac8f0ffc1f88cd6ac8b1b2cb08564388e64362b1cd639055e0ab47a756399e820ac4863541b8be617c4b1c4bfd8f2e1e443bb90c3218e1b5414c906b00f2579c14582dd20ba) (ReplayFast.packedGroup 6 0xbe458940998f9a0262acec6a10dd92a2600286c106030c04ace8a8905fe0bac54f4a89951e0bcc544559d860229c453982ed14f10c06ace830106160bd4605559dab3a0c141778bd0ae0305441c156ff849a3f2ab7ec6a1000959864fc8fc108e637f22a7c1470a9d57fe09181291765444e09196609ff7096c4fcc9f91ff54286aff8fc3068a426a7abd0a11e7e0a4c7ab50a185520a5c8344c9f852e3d0a4fec4571e0927e61a283592141235e3f388d72ccd21d673f83431d8520c62d785dc8207040c59f47d990ea133a081c30514a5023e1d48391193d01c656380c30ba607d44fe89f91932444c20d814128521f7c3f2883110e21f143ec9625099a133c081807101d2113c170808f0f755bee0fd95faa65f050cb79932f02c959b62de85dcacb7363cb364005800a596ab79c57d02865bcab7ad6f504b6093c73b56f983be0e0ab7bc1412c495bd6872824d1e25171e3cb879107b60fdc3ba85c714d5444e5638c99167e01840a0952b03ea444ab79c44d20031c8c2a84ffba0023f2a7e0cffb1f815bc6133821f2dbb0ec413656798b62165a002c0050c46189cb3c826704421b2cb088f04acd7193c2be966aacf359e4609cd8f2cda53b454b4bc3adba0c0c5e18c3105e6304ab77c47f08e64322b76ce77219611fc87256eb96262c3c17d8b18adc74c0c0a956778e4a0e5c39e55c983ee048c1f995c902c544e608981ea989315cc6244d3785a244e2546d6eb04cd00162fc9679000909ce168882c8433010469b8210800b2a34b2d821904e61b2c6c78004aaab0b448904005800a2a5c36594ed98260be461851138afa53b2265d4eb2a5509ce546965b043217cc2f886cd04e60aac7b182a9099509ce2f985f10d9a2a34b2d8219000a2a5c61c82732d76444c628511b82a20e02889cc4f0f4a189427280c3059e08d430786b31aca0844401882b26820c4c0fc911304c60e1488d868f0cd6133443d884f0ebe230a88dc1f91aca084440388590ffe202c27280c322360b84267887b109e5552889cc4f0c96084c10f9113183d09ce546965b043259dc0028a97187213942f985f10d9a0b3cb2d8235151a183c136826705ba09cc28c80df0ffe3a74982960aacef001454b8c3909ca59dab65c5392ba159ae3d588ee9b3f11e479248439b3e1ffa40fc8431189001600282ab1ec60aa46c784cb8de60b7413386251f3e11e47d640058996183c11a881f0c4a3594ae7966d0d965ba416784bf098a0014b7696cb010a19e42db85b52cd61c4cb3e40058422201c42c87ff260a0014b058f990e26228a265c81f0c9659b436596e90d66573c3d586dd118a21e431284caa237446c3898440903f183cb3686cb2dd25b8c36a826704260b7411a8f131f56456c019881f0a312a4661583111521132e7059677097e112c548848f09955b8e11a8fad2dc659dcb6d40058cda001434956cbad964542b76c6cb05ba0884b089150adc7099c16e915d0db64582705ce0b1e294a3678a92af08e64a329a2c03300823a6299bc66d0d1e001645888b9260a202400282108433596c5468219268a0a4c15582a71b1e1b2c99b96c12d765b44b4cc71515e14d1610c8d8f151a0a4c15582a72cb60c1c18486cb157e138c99bc5f11e2a494c8ae82dd04ce189499b8e0ba4e6119c94642e18c6a382a10cd65b043230c454b82f918260b8413682630c96084c10f8c4f183e1eb4889d6e516310b8654b808904e71b2c61c8c3116320e1427280c303f21acc03080e90fae1f4c3f18871099e112c2268c4704e63c3c0b1857f02523102139c7910f3615a42b281d90bc90866b3686cb2dd2596c2fa821904c6087cae796932a965bbc02182e08433596c54696ed0be6573c13396e30c4a59b436596e9059e08d42fb860f0be21e7c1d8835d22265bbcb3993372d3257fc1b781eb05be4544b7883b9268a00b410887ff260a202c13985eb04315bc6206840f036a5792b77c7970f225bc2b71c64f0f560e14b36879703da075c0ec81db05c6579cb7996e32dde5a2ab79c7970f221e6c1c183c32de31dcc38a966aaddf15f439281410e7a235c46788d90fce20c4427942906d22a3c18c842907b60f52b76d66d2dd7087c1d856e989d2138c548511386aa0d6488996731fad5b9e9058ecf08ce485a8a8d14b22a2119c74e56e58afa23bab71cc1906222a2aa74c11329d15b86414880104215b7e4498846adbb0c0c5e18bcaadb700e46d29590adb300e404b8da59b4a0842b6bc44d0c9e4a4aa61c16f298653bab43d40508294c9e9938498acb759e4b1e419b8336070c0ce5647807a08420e2d64718a1059e2bf881282c7059c0e2816286d7072c0cb436791ae233c3f8883106ce0dac1a081c52d0d58f6b32965b179658f454b56d595e21c6c56d56cb8be617c436696c788b603541715645a69a016cb225653ad8e48ceb299232ad8f0c1c184968f071a2ab2b53c30706122b02b47c30706122b22b41c1b508294b6e84983451f7548ce66a838d19312a3654696832466098c13686250be65b1c96d96a71b1d4b6e16e96cb08f25a3a6c7cd8f060e0c241788a9ea44b4b6c91286d524455b4e1d58b3ead93015c118543d84ae08fc7325233ad0659e4b324b518ae215dc5a85215a42a48ca7a7d6c91e9d42660fb943c9f833f041a29098ad1f5a3c86856d195de0c1466a56cfa1a2)) (q (ReplayFast.packedGroup 6 0x2132471c6c12dae1b14b68978900e20014bbb892927021b043cb87910b860c1456d96d10afa510c57488e30b021772a21c7ad060a0e8c0b093e314d505861fb81250b3e0582471d77903ae4ffa038c6c10d8a15f43cd963d000a5ddc49493810746238c36486cb059e1acc65d8ac72d820184ba080711996087c0a897270706116c192801901aa510abc4d34b000a1b04b6b86c90d961b143cd96d112525ddc9c09789060a07dc5698af12e2e212444496f315c65cc43898adaaf131e6c36286c12dae5b44002977712524e041d186c90d9632ec56397892e625d0466557898d825b5c36295c52da15b5eb6b94050d8a0c2418386c10d921b2c002879b2d1e24a4bbb8abf0f564e041d197892e6215f4327972115855e26362968f0d8a0c1c18497538e322b02b82c72302864c4e989873cadaf1e44ba997052ea60014360974b0d8a0c2418386c90d961e44b478abf15961a24bc481672e862b0c22b96d6af131b1418383092ea62b2c00286c12eee24a49c0974b060e0c2456086892d1e1e442e297432a6e193c2c092b92c26167456257538f225e24aa980050d8a0c1cbc480cd0d825d2cbc58ba7198e0494ba1975320ad5e2e00286c12e961b143448307082a57cc09a83ff204d5e263628309060e5a3cbc3c71515955e1652a871514ad14062d685012a7d5d660f79758af071a2495757818b7e178abbfc7190e2a2b7abbec29920d55dee3cb87910ee612e43ba57798a0616dc2ca5777aeee249c18289faaeef0c1c184891692535ddc4ff830512515dde183830912315dd62cd8544a9ef0834105820f29ed5dceaa386ed097203dabb8c3f30cc55dbe3cd956326620544b08972b0acd5db643c884caed73a341269060aeab42846fe846d1f815cde0f983f308512a2625b86ec921b082c13146c58d8a1e444868a892aa61f32544d755121b1b143c88a89121a554cb7e490d8d8a2a24b9b8c4f2dfa2434bb5945117115dae6198c4307365d84a028c52a7af1e442e093d6aed3213c0fb8428961f17f430186cc95132a243c89553161d59be3d69720a9db048c1f98160961f53b4b3786c50e2a2c3aa76d7370d8a1e44a769553152d513e0a187230afa07dc3d683fb11864264424888911a2513a0b0c1ef02c210a2bb2d40514b52a2654494052ec95d9e0ec85e2aecb1b1438c9763985a303c17c8a92961f2c3c54d536f83ee0fccae58429039621343f8936eaec304940fb83fb0b46230c0b0c849109a1f8c3f88160aebf58442b34b7d87e60f745be575d82fe0a2ab37c7970f2259babadc1e501f55d660919312acdf1a94b3757518f2e1e6c192975107051f363e68a44adfb5bf461944fd89fa158ababc6a50ee15d5658a8719163530366068c2aaea707fcb3e804301f15d460ef83d8ae9f193c39e5737ae6e50143c897372aa65d3c629871b18855d3eb9b94050f225cdcaa98a88ae9b010c098574b8ce21ac2606c2fb18195d262e581beae8f082c107837c86d719ecaeb416186d605829e4c5d127921d0444988acae8b18dc32e57438c6e196ab9fc2fb16f15cee60782fb18595cde362965b8d9e596a361c6c70d8526663c895528d8b4d2c36086c5000a5cec58c86c1189e1b0454b86cb1872265c4cc93812e6e5cfc62397418aea5c0e0fa9702ae7f1b2c364879b2e6315fcb98573b8d821b14b9d8c40ae7b13943ec573b8d821b1438c8c4eae73170c3ba5737875230c2b93c1512e6e0452b82c5c527b559f63cf9628ac4b0e6cae555cf88022dfaaa9c5bd27b51b169a586c4921b243458d8579188524362be890c8d8b5a2c36295ce9523554cb12490d8aee2c52362c57d2d16573c3d5864f000a1b24362890d0d962a44360865b2e4e1e6cb3487192cfa5c84b9c970515295ce62bf9739076248b2b90d7212de55c1618881f52e095ce62bf9738ab9707dcae55739843e054498f97378e0e0e0ab9ac64f2e51572e09183f32b955cce10f8266921b2434188898b131a1832b98c4fd2e5f158c2af814f08b55cb621e84390abd5cae107843d0e0e18324cec99b133a18327fdcffb1bf95ca61c99666ae4f1b049a5963cae4b0d1484e5723a1ae119c86757218e462214467873cad0b193cb425663841a082cb315711a2262c540958af4921b2434485860cac5f58bc12b952cae1f5c8c63956fd95320be460a56c5ae225b125fbc7190e2a2fda544c7192ce90bfe03e828a800b0014a028a88800b5c3c00286c105d61964b7e86ec85d75c8417f82ed05d62fb217fcc7305fe2f62b90cc17179e0bcc61a571da23a0b448ab571185565c72b66d7112d991f660a387d8ae371c54595570f800a2a24aa3970f0d825c6c32c97132e420bac17687130b7a2f9a474c8e9032d5c86b8987130b7a5c82b91cc710e2631aab90cc6b05fe2f4ab8fc1432131531e38a94c6ae3b457414990e6ae3756740025719891e51e2b8bc3f90752230ab8ad71505fe0bac591571596060bb458347d9889a1c9c3ec5713ae260bfc1758c70ae272f5c1768beaae230a4c155915eae1f00147b180050e2a1b045e68c3305e63052b86c24f046e3a3a90bd223242e11949055669873a59a2b85c71318595c2612d8241049a418a544c00515123d8e32c959c9e9f3d8c7a75707948e0bb452653fb82f216e42cb45bb8b764feab82cc2f2e0701849974b0f982e0be461a47cd961e) (q (ReplayFast.packedGroup 6 0x1e4410c85dd0b3617940ec81d70d761afc25786590dca09841c286370c960224b8b80050f2e1e6c02f857d07624b24ac3820f2e5616644b282c712665aec20849338d7e5d4420393ab126624624b2c3850c964a1cac989192a42259202fc791043217940ec86bf0d76196436782610c6e5c5c0028291046a1e6c4958a6d125a4eac1d892c92b0e4a1c1938ae508ae048cba68573206e017a46bd4290f4a235a10cd70f04325c5cb27cd270afa291a10cd717148e0864bc482fd05f22e8c09180611cba593cb5e8134af130864b8b8d27070a5e246378b930f5a0184ae4578980c213a478752c186221eac98a8c5484335c5c10c8a46a0a307ccbd644d3953e2a9c52e87af0246572c0e596d684335c5c69383850c6e192c00282350f221e6cb8397910cb6131c3078aa50762537c0a8931f09a6561c2ee9633022e166c10c974d25824144563978914d5414617d86d914c6048c82852c1953e2a9c52e87af29d92a96b8b8d27070a2a94960872302865d645638a6b0f5a572abacc2fb0f56298cbac873c954b2a7c5538a5d154a1ebcbbc53998dca5c3a665cc8325822a92641cc8305fa0be46654c8398da0c4464152c195860bec5714b2b96820be45954d279a4e4b0466a82f919194b0696093989a4f5e6c5774a47af5e349c52682fb148d5ebe59f8a5305f22ca2bd6c3f306bd5e6e9608ac8ae3b39ec23690d4ac0f1c941af528787621e443cf87972c4e1e6c106867b00f25e6c30683252ade077cac3480f83b20e0202fcf0f250e4474b8e806100be18d4407528bac0e4a2a81fd0e106b240fabd5c4112ea20ec2bd4c1bd0a7206da972d54525ca1602bd3c6590d461bb289cc1170229043e0879138af4b1ebc21457a381025e6abd0c6d925715e7e3d68428a3bb42f41a191dcaf3b494c36a9250a1473f341a290a2af2f5e5c36d86d51e295e5e78986d91e4933e6b608cf8ad87033c26d50038686400a1afc7ad06bd55be3cb82bd07aa5e6a047c08f2add4a3e3d696c284330a44787926d25524a54019866b04320844039880322ae4d0415e88af24993c06bcb928f090a11ac780528f9e3a11b494756b9ad721b6c36c92b6a3cf0d0c8f3558784c2561a67cccd708022e8a5aed257247211fc7724b5196a215cc2be857919f12d465a88b570ad62d72bcdc67b051d5e669318f0f24da119c94357979e1e4a9c2399286af2b3c3c936847f254d5e4e96a8266af231894ba1540980225022bc7c63f08ad5e36065814d00b95e2e00e8019001e0894979805c994b335c5d183ef1949527657c840116854b263cd972f0aca5cacb08805b2b0e098a4b5d5632439252e9648a0307462502499c965129624cc4a8816f29392596bc5896b12e259bc4b2578baf1228fc3d494ecaf131eb4a76578387ba0fcc1fa8b9eaeb70764bad549d8f5a5272bbcc1432b955dde10682c8833b0fccb9b949b03395c5ea0c8004ae1f188cba157078f3e1e5c3c896272e8617cc36656d783e60fccb9b949b032552760f983f3293a5cdab60d6c105f65b423eccccd197a1f6464d56d187e60fd45cb56c187e60fd45e0407787b2104203ac07700ea07aab4ac113078a0caab3dc4b30bc5590e02a845aaba719ec14554ad821a574a8a9d64305260aac8b0915308e63a7a62bc08103d50586b4a888e80e30aac8a440058d8a01c40b08005295a501462b54ad96560bb45a04c57a95a0bb462b54ad8e2a2d0a89dc1d72959266610982d882c300144cc8005280a44ec362816105da533ea678cd89c7f11fc71f5635ac6a42f414a9070a27744ecb3d561d8a5a5872b3dc0050f22554c362816105da1c54b2dc719198d510e106820f13ea592c4eb45c7ae8e271a0b0c1610b8e01c4a21913b191d510e0b085c7000a01c43c894432aa631f2a21c5c700e205843898c8ca5cb1704aa3416182c244eea02800482c300140388161227651445ca513b992231c43c8839b2a8a554c2b4976118fd322e0ec967a82c3058400280710f225144aa98b970e262e420b0c00500e21b143c895472a8a15a40b042b18752513a0b0c59b2aa616bc1588c731902322c3d683a902c10ac60f787a508061c4c6358c7b2e2e05bc42688470fe22324158819898b70ea4a21400580e21b140028aa098af1c545964aa1ae0e0bbc1828b22800b01c462b800492234b94aa640058d8a00146c78ad30d7e1af4488841d05de0bb455f8acb1232245c06393ab28a2298c5508ac58e262b02550c1ef157e174c3c8879b0b7a5cc42f18ac303ae5bcc0a1913b111e1fdc0b78ac492231b146c78ad3000a316c4888a9f121e2aac9d581f707525c5c424888928a229745508aa3288715ecbb04aa19b1e1afc55086bd0f365cc4b798aa498b71b146c786bd0d7e2b4c00287910f360c140fa8c69134e26a49d5970f0b7a5cc42ee8c6d0ad201841d1932e98af1b140388d8f15d3170c35295e495a72b4c554830518e12b4e17782ed159124a654e8c572e82316a158c2b129dd171e038965b280a171a471d4c71921171e36282f100e20c1c3c8965b2aa65c3a038c6c50d8201c42e38b3f060a4d2c52945c780e21b0436586c5000a0c1c1848b41149a5d0ca028b3909c6193cba59783168501c6bc494052f125b5c36086c90d961b14002879b2da224a4bbb9381074601c418281f70f5a2b4c47197310b8e2b8c21496f3111a) (ReplayFast.packedGroup 6 0xfec530416380c2058a499c00512661abcb5d4a5f8b7e1dd249dd59b1276330a528c1f703de298a524c715172d24ceb8b8d2712664b0438a89bf935a0be4647493b85f231f2499d7171266349a48ec91d158124ce38a8326925b1cd49114923a4421cdc953491d95b60bec55148e387462d0a3ecc45b0acd0c9e1938aca811f023c1888c828eef1abc3bb4599937e24b2269cba505f22e520d2cc9105f23362050c10b2e99017e17d8a5c803f06943cd800500be007cab186592e8e18dc05096890b32252c26945998fb2238c2be859905f22c9a471c6bf000a238c48e894113e65c0c4f6491d8f365d1c26948e38d7e1e6cba3893b09a51f663cd9747000a26fc26941a58142017cb8b80051a4e291c1d180611cda0d641a18e511d72042c05b974c8143017c3cd801f2ac618dc325971701421964b4485c70d7e1e6cba38005034a2474269c4d32755135e3cd97470f220dfcb0e976689a75d1c05280b524390286b8b85c70c6e196c2fa97172e1e5c1c693805f0f36007cab18a470afa1a3405084d30afe5d4a269cd270b025af4bc340a19a4e291c2be92c9136e1e6cba38089000a1e7c3cb87910fb24cc42bf88e3120a045426b80a109a640dc17d877115b629ac2cd936e814302c405081fd2655241608b850c91c7291c3cb879128d6134cb2a90368fb3349c2c096bd0e2a0c9a2e3c5c715920e8c52645c787360e7452a4367869e5a92047cac51931007e31b97170f22023c32c801f0ad206942ee82190b32170c1b345998d7e1e6c2cc857d167916662b4893316550d9e17c83670afa2c9a1b3ca5f1655069635f879b034a15f448289030b324eaa0d2c6bf0f362954496892b0ae615e49d58ae52e622b7200fc08f0dca1e5c3c8968111c618dc02f8b33011e196449187d90d7e1aec372864b000a1e443cd801f034a007c35f8089016a171c5918b4316722be4a4e8b2f0f4a13943929667215647fc1b382bd1a6d238e31b808f0cb2248c3ec808f0d7e1aec372805f0c6e00143c8879b003e06944714929ac86159a471c6590c6e192c4948ab08fb31afc359879b2e5626fc3ec93ab2e62238c17c94ce92475c5c0028a512f0e1e440029717011e1afc52886bb0cb21b9402f86370c961e6c00f8923034b02c405081fd043252c42e081b5034a1604163820d2b2655bc97a81c10ace590ca914923954a57dc4918a4894a32ccc5648a55156a2bcc0a087a92b9602dc536408f9666017c3259717000a291cb8796bb2c9e349c0478a51158e2ab454f8725028202dcbac4a5194a22a7258fcba313630bf45c749ad99ae0bf4639493b85f224ec4d689b107525d02558c6370c960be40fc8b2715ee2c7c5968aaf87f623d6392839306bd171e0fa86bf0f36018455787a511ea4c542e38c931732325c9d584e50a0a5cc464a8133024a402a557c06103ea32746398aaf197d24a6b8b857d05f22ac41d486bf0f36294449489a3171a4eac1fd9731250d2ac65288c6094bf0be45ca8c5f19220e440a080610f520fec84c857312c9292652694412c0e2922491d66f0afa1afc3cd8a5112262adc52f93ab289e0fec5589731124529463d688d79b8e5b9200fc01f04c5023e047857d18ba294417e88d698bb15f418882f90f5a4c5462e408f87520e5c562808ead1318dc32c86bb0d7e5dbaac4caad153b2a745595441a8825624b37c3a9072e2ab2a20cac914aa0e4455a4ac585fa3152557d42901821394a20405f800a02dc02f4aa587ea0fcc537405f954a001402f8ac5057a2aba943c1f905f20d7c3928c610e263162557c6bf0d76196437282610c6e1e6cb44843908b600749d596bb2f55248e49181f706be1c945578713156d32165648a5514da2bccbb08adc958b017c55286bb0cb21b940028ac5058d26fe50182f9137d2b1631b879b250e10e4b444923958a2b2a02fcaa50cb21b9402f8261000a1604b3782c72daa321449193aa990b1e443cd820f2b0e16f4bb347d9a9ba321417c87d909ca32f2642d4dd18be31dcb9e8c84adab5af4bd5566f8dca5b54491c43b086e16f425d491d9246247448c892d2cde2412bc4c1d70bc55cae50082f913755b5632c9286ad130ec40a881152e56561a964c7ad0f562b1a67cc92705f6245a641c2f918b92a7617d8a9c954b001405b864b00be5c3c55297171a4e0e1452380612d7607d42b492c119f24b24641857f2b894b2639188f506be1e9466b52c186220bf4931c71518e5235e66b88d71931414638a8a6ea07f07bc0919688954b15a41c280892e2e349c5238aa50afe134cb5d9037adaa0becbc3405f800a02dc02f4a51a58231ba193caab05f62bc210cc1fd0bc9017e31b879b0432196435f805f14a22cac1938b2705f22cf64a0893f275615dc2b88b3b2e622cf2593c6bf0f3624ec49c93ab0aee15c45929731164d294602f82190cb218dc499857d064f18dc10c86590f2217940ec86bb0bba1afc3cd83b12592561c22b820f14a24eac193974d207e12d49314a51886e5e62499c6bf0f3624cc2b9896505f228045018ccd0af24eacb988cc492cb1afc3cd89bb137e32149d585792e6231fa499c96505f224cc65e496598ee24ce03084e51e1d017e3c882190bca076435f86bb0cb20e1431b864b2e2e1e6c02f8a4d14aa24145208903275616649648a510e4641422ccc5770ae2293cb988a5080bf))))) (q (q (q (ReplayFast.packedGroup 6 0x5044b0e8fad053a439a151c2a305723d0414f8f5885730adc15c411381020f340898184ad0318dc366567da70e12f2b37c16527b2109ab33c7970f36159c0ef8594acb7169444d8854acb314a42938fe2ac930bcc1868c7c9f6714e4b3e48c79f66231ab0ed41122b9440e320822c8dbf1b7c5c647fd8cde1ff44165063a0c6440ab03cb0b160e0bec58155fb8c825922a08d5fb053e5042afdcf47054a41c2ae5cbc7179a0e4c5e2559b978e2c041d48bcca43b4b8414f92e285730a9415c906aa2bf3adc12a90909f67487483a82a51e95231e8af8fb3053a43ba36fc8c70dbd4be697c93e4ab1746048b9847f1d4556260328164ab0f149c22054fb9c72119472154dd8ca6194468154cf8ca619445b2548b83ee522a97cc8c7167943a6039958aa09314942908513209141ce836851b20e53f26874851f1f91418eb84970d25f1417e5e98be705f62fca741c04b009a417a1cac3a7072a3062124c2511d05091e1248e8f1cfe39941238e6c9d1f418c12982391d1d418ea678ed68493092412e824504a2418a124d11120b60924859511184aa08ec888422f8c8208baa67c23d1d094d5e30f9356a93b14ac28f920ca92b525472a851b1cb55256295851f1de151ae897829f23854e0e02185332799440e8818eb528d639a2881d10327064162881c2550476440aa41ceb504a639a2a35c255047a3a0aa33ceb71cd20a7c7495037a06e4664a338ea6a06f40dca3384611d5140de81b8eaca8cf11b423c9194a89f43ec751823b20f950a6a14848308ea3a9aa14cead08fa4662899d133236950368dd829f225950268d48eb108e647029f5c63726d14f7617b8b22a6574cac9c9cead23724dbe23f9198a6574cac23b84851d4d4cae75a847923414b06bad913b01f657ecb214c6187c23182887d10f215608ec76752bba4163b3c23f9222a50f4a1c7748edb08ee3b82943d23d090a11fc91b523dacb248f290ec29f281945f616e95d2a2673ac423c919ca1ff013402590fea2630adc9f9512b9e86119c7a249058e0e2412828c03d1ca901b633682a500da520c04a503f9d2a0a7c736503788ce469a818d17322ea119c7514fa1ad5a0aac7d682a92d59321e84382b71ee132166438c849ec73ad423e91a09a6f423c898829f239133367a786c4993744a414f9080992f420c14f912a965f325c59791a108c246b264bd199234e11948dc4c87a57644cc14d9090990b449c8c9829f20fd320e3d793dd27cd31860b68d4298bf485c23b846b241131760fb83a90e460d7a5d2c64f0dc52e663cd863f2e5e5e3a5cbd0490a3640c25c7c61515b92e363d7842c967b1ebc3704b2f88d611dc8ca4b2ba2fa1cdc8e04b1f88ce3e8236fc7af0dbd2b963d786df118e4f9256ec29d2db52b569d7975d27252a7605784be949309e40bb840507ad26fe13c8407058d26b63a0816f0b42161a474c8e90ec9266605780f892cb2984565493389ae5b042008b1e8d4f1e7c33d828f2f4601f40f541cb83960efa26bc9bf062226b200fc93328a2007a0d2c5c30989007e0028933034a1a9c35d801f09ae5024b5e85c3098a5e9c22444d7800a24cc0d286a7080e25920d2c1a509ae2cac38a8a9c89af5c5c0d2978489a715f4a1441638afa058a0d2c1a52e2e135c26989990e2a2e9a4ccc2f91491135e8288a6c834b069438a84d692cb001400f82cc91c73e1c06f8ece89af24cc0d284d712ca282c50386bd0d761afc7b1860d11c632fc3cd9741199e5cc4b2d49658d7e1af435d879b07520be43d696d11382270c55a9737190e212442687e30fe23d8c3069731190215ecae480df207d135e0d2871509ad166635497768a03083416244d7ae2e135c2e381a503de24cc35f86bd0d761e6c4978acb12622aac56b87ad2f3e031c55a884515ce4ca4280860d2e625dfa280c933003e0014359879b0cb21a8cb6e82cd05920544208826f078626641c144d7954a0b662008aca834b24ccb8b80050f221e6c2cc8add2e5606941c28b3305b21044bd393ab064a4cc41bf81d90bca135c2c042d995ca24ca0d2c00512665c5c35f8ad515ba1394a6e972b0ba606942cc81ef003e048c57284112f4e4eac28087a905b1140656e972b2e2e166449980050d7e2b5427281232f4e4eac572841129ba174c0f7801f12ca0b666388501064a01845978325083a174c3cb86b30f3653ec0ae81690fbe0f64994887104de133c16c844b089a084cb938ccc965f00143cd813d06fe561ca17450198e2107409181ef0762326c7c394cf0282037ca7d816f0a0233424b2cadd2e2e24cc00286bf034a2b5427284012f4e53740f786b305f210a44268879099e1af4030844d12ca5722572c01f28ce001256ed7170b8e5c5c49986bf15aa2aa406381a515920fec3d4892b0ba616640f780050f221e6c214884d0fe25e9c9d5812315ba2b9459785e50bba166c0cb81d902de158c2818aea95bb105c0f781432b9607542b4856f02de177456e85ad15d52cbe2b4857f19092b5656a8c7705f232f20d2c1a515e52c9e9968114843b014410e45cd88161e5c3c885cd0eed2b160fe94949573168c9f5448d80c213a432787230286123255ac5752ef12ac62bf85dc94c3298453183ef157124464889458811f023cac44a9f87ce0fa45d34a9d965a0be45a1419d8246067200fc933003e50bc0024a6187c6) (ReplayFast.packedGroup 6 0x1f0c42b9325088200ec6a24d1b9aee0d646cc4cef8ba6173c2bf8cdc8acf226c3de92f50266159c085863b0e12183244dc015004e04ca440c0112b851ef631c872b0c191256676871319dd01a63de80691136111c29b8449008e121468e83591a4101a63de8881090a111c03485110a521252034c61300d21b4c3ae97eb2bea227445a86911a5e348425582b71a35226e240889a9a53011c29a844880d311dc0348d288f7b11dc694406989021ef425b84b3095201a444dc4851a7101a622380690a2222042948485092922062428d3a80d3111c0348881090a346a440c8812fc21214697488190d622742428d3b0b9e169c0c68495aab23472034c5cf0a7614bc034888109e2355c70c8e031aee5f840c6886b113a169a034c5d30b9e1744434889b1ade35646a98d450b4e125424d818f00d2352c6a782bf103a56e43bd93ed0afe33926b7c89b10d2173cbf08e052fbe35ba6a0c045089134d632586f08937174c2e780730cde126a457c7b32d35111e6e586250c4e111c71387bd890a3502223c6251a6a368431385f50be6183c22184470f7a129c7118dd51c360d64aad8d7a8f7b381c335849310d64c243e1889d116222bc6f087bd1c364d4471184c10eba57d4986852905220a7c6bd8db3273e4fb4af35351afce5f8a3dec5cf0ba21bdc6ea84f109f2388c28f80ff0f7a35ea69ac4851a6a1b4c3078d211a5e124cbf593090eba22c469d9351096a346abf5c66b09264bfc345489989262264afa4d358902121423597eb0be217d42218d2d1a6a1274bf74d3588ae34e42a98d34afdf34e469a85530a0d5fb670c85531c3d5fae2428dd5094e34eabf4c4d52c855f8e1ac97e2afcf0d641aa8d7b03663782bf1d3cd1af522be15a88ae9b071c6c6c140a1835e0282bf0c5d30b9e5f82afac5cf2fc913c62e785d10dee13c26e5cdcb2bea11e423b8d3eabeb372c6f88d29890a34a26e5d7e31b964cd66f2846d1a5137562e785d10dee145c6ea95f509e1376e0d893769bab173c3ae85170b49372ebf18d8d2fce5f8cbf48deb0c4637cc6c68d291b96376c6a84dcb80661bdc2e785d101c20adc6e587ff100e21fc3e784f9001602526e5c519069e0d0c11a823b1baa372c99a8da89bb70d546ed81af2e9a042c1a18dcaafd35f8c6c697e91bda120c69457e98bea54ecbf3c3591ad55f8e23c847508c25f8c69c85f50be2173c6908d2d00824e5c69a953b0aa6347422e852b264a006c42b9391113a14b4bf28d3aa72f173c2e8851b0dee4e5c45157e58eba1692bf1c6231a814e5e9cb84f08927174c2e7866b09255f860378494afbf06342d34899a6122262beec4df19c95f6e3da85dc8dd31ed437444998cd612626aec6211ab91ff610387fca62b15f498a57d98afa59dabebc05b2fad5f563da86bf0bc6076c26f57cfa58608cab91d7cf06b20d0c7fc56efafaa5bbcb9157d78c8e116abeace7f1ce2119473957d38e5e1592be8cdfd08e23f02a79c3cb29e55f3e7df8345212d5f36360930f2f935f241724a278bf617cc32f47038e06289c38c8a3e8e071c6c38a8a228dff1c0c37f87a0af971cac3d087030acd5f26068828cadc34e3c31d964300b64c3a189d6e106255f1e31e8230af8b0b94be1c26127595f060f8840301220662bdfc74d07b15ef61fc842aaf7704b409793c4af73188c32d57b7885a074442487e326654f860fc93e0af6b1c8c2ba873caf6716fc2ee57b183ca137aae4cd89263a125a9f0d3e101dd55a61888b8ca9eb1afc9ecc7b50de140060a1857520014cce0fa94f48f0f4f645c646e38f0e1b8a8e9d33323a5156e2ad805908b93d8e1cd95c897ab0114ab44a739ec63ac48e0847f233924ee5398bd515060be45f4491d927624727b1cf63090e11ec75357af8cea1292bd6c4572f1e5eae32187a0af4f589c32d57a3aeba1982bc2c63d04c52fde5fb978497a31304ada84bc94e72f4418882fb14e52f465e882fd14f15e6ea5b82e90d965e3abc3c7490ee1414e9dc9052af0b2fd438d8c04af032fac542831118015dfe0fc92f8994710ec21b84c287d30fa41fa8ca2aef307e4215576f83f21ebca16842a974b1eac5d25767887610dc30285f70d6212eabaec2632eb318f432d56a7aeb25a9c188830518815d66bac8ac0a5bb2bbc1828c4e984f4b741f883dd184d4b7696e8c2caeb32b6c1838a92ad4f30b4b538cc2aea730ccb478cd4ae631c8c2b8968cacb317f4b214fefacb2467c2958feeae5717c42fd86b0ae4f139caa8571788ae5c3e22e805509b95c368cf847f1d6520ce5fa864f17e50da633986b08397212442288331072072c1b457098f2e1e3437557078b921de2b81c0b7037d0b2e04482caadef4b2c8c556dd8f2e1e34377550b876e0df20e1c2ed07be09c43d786b703860b540e381cd2a15070e4109329107621141e081c327c95b6ea39947910f22092b6ac6570cb248bab68c2610cc15b061268518ad5b06340c88fe0a42f0f8c5e04c5fa42e317c909846124354f5617893d4a5c33d3c97055fb8cf657ea9c1c1b127055a263d9978094a307d452844fd8e5613f2b3cc74b2cf159161cb96f6a8731ae4a1c45058e56141228cc61b0a3116ee3a585baa2371ccc88d534d8c8e4d32a66c5d3299958763209644a7d71b949f55411874a0e9c5ab52e38e722caa970d2e1243a4b8c14e8f7a879b)) (q (ReplayFast.packedGroup 6 0x16f42a18b5b0236217224ac7e50a0e014403484470a12144427d8439092a114c56884ed0cb6550c3da86bf03b207f42ee84dd0ac6127c25084a70f2a1ef425180150acd14263a985088fc35134214450980a2141c2b181d90bca1ed43c885df03ca157c3f284470b7a1f8422984dd0cb6129c284475380a2174c2e7878f0f3617742f281db0ea613742de8cdc8ea70144283878f0bca07642b084390bba1cbc39587e5088e16f43a9485d875215f467747538b9e1f8450e87528fcb01443c4c7b30b8617723c0c7b32f6513ee2e985cf0f0207640ed81fd0aca1e6c26f8cdd197233b45a48ba9024a15ec27d47818bca1e3c3c887b30aca5ec43f0450780a2111c2e985cf0ba22b4428385bd0bba177c3c887b503b21e0432d863b2fa65f723c0c05100d2176671084831a7d142602880690a11141e568805100d2111c283969b2a8a50140ff87910f26177c08887e10a1a4db42fe84a70cb6142671084751be1141e02885cf0a0e17743da87b310b9141e02885090bca07742e18ad1088e173c3f0878909d2141c35f87e48a0f10f437f84df09ba141c2868453093e009c30645098b862b440288069088e173c3c887930bb21ed43f087890222137c26e84e90a12114c67e865b0f012b4602885cf03b6177c2f287b50f6616f43f080cf10bb1e2427487e599fa34443898d128fc3174c2e7849519b91e2656c8aeb0e262bb23c0cce51c42129c2918df08ea7127c30644a3894637ac2958d768947146c25144ed8a22386c28d851f15c1128e28f8d6a88a3060ca1b41d38b6e16420e7d5ef19d507263d9878080a3073c02885af0b9e174468585bd0b8633dc3898d0c80a3073c42e80512bda01449f681cf0ad201a43c485d3039217446748cab196e2d1c1d4835f1a420f8c0308ceb280a2b3a0e7c0510ad201a422385d30afe128c5688b45039e33940e9849508a2586432d85fb19823342228c4a3088e01a42b480510afe2b445a281cf19ca074c24a85d329621ed42f181d729aa165c2c9875309da154c6608b4d175a33d409285a31a1237bc2308dfa83a7137426c81db08a6178c3da865a839f2d1422380690ad201442bf84a315a2166c2d785c5092a4db426c844b0aa61c6403485cf039e07240e98d1516c62eec575812509d20184688815f0fc21f943f6886115720654245875f189a10fc3548450968b111c034856900a215fc2518ad10b9e1e449ba8b4519ca175c2d784950d7e1c646888b63177613a40928aeb1af6033c7d9804301e912562e985cf09292d162e985cf2e864e6431b86cf0d7e1b0432f801f1b7a371430b97eb0e261d7467685af1b812b462e1940527fe33940ed8d4515a234bc26e4ad18ba6173c5688ced16922edc65c47818b625e24b3c44a3894615fc2e785af0b8633fc38a8d008e9f1d3c3a9860c894715fc03485d316a6128caf78ce0894701a42b4857f00a22d4c9f687890ba60724af78cb5168a32a41d48d2106be01841f18acd280a338a24ec6bf09b901462e985d10f0212742518ce900a201a469d8e230f0212742e884a30ba632dc2b48d1919b634e470d8b470a5e0ea46f884791a4134ee2e985d109461e0424e806900a234ec6748cb70ad2111c3c481c91a8a33ac5a383a91a420d7c23c875f1bde12a47124d3b8f021274251805100d2111c2e885d3196e15a43c481c919d235145a38ceb07521d841af4d198ba2174c2948b4709f70ea467744a38f02127402884470ba6128c27d857f1a8a3384668c71b19e913ee2518781093a014403484471c4613ec2e98ce519c1128e3c0849d00a215a403484470ba6128c71184fb19ca32d45a28d391a7513ee034851109f634e470d44a38f0212742518051087615a403484470f12174c0e4857f1a8a33046718cb5168a0ea4690835f08da01843b08acd1a3237ec0ff863b258133062238d4500d2174c3898cd1197e0ea46908cef08da33026a2d3ff0f661d2c0ee97572f4d33462e98b4f12864ffc3d9874b0f7a07743d08ae92f4d1e06028856900d2173c42e8d4516a61e0438c8b628f03111c2e985cf0f021c646768cd11a96114c32d954729622bac5dd80611ec5352ebea97431a22137c27480cf15d533be3c481c903a61e049894cc18a52147cbf68dfa96a715fc2b485cf19de33fc5a98cc107523484030941315b13516028885d0afe15a403484470b9e388c6728cff1a722d4c6608d3b9c360ea42a98d2108da37fa69cc0691baa13c471387c3095212c442b8df11ab61874b164d1d819e137a684d5711a3a35dc23685531ad9339671185270a522b866f895591af5217603485cf0ba2332442e8d092a8e2b845ad8ce51a15346e37f850699cb15a45dbc3a900c2348242ec5d10b9e33242e98ce50ad201a43c481c91a1613a45ad8ae1075250141af8d0d07f64fc45db40518ba6173c2e88051095e12b42d78ce50baa217468484e928362b8242ec5cf0ba2174c9888ce488a337cc28d8e1c80a3129c68d84ad1be612bc6a88d3900d237c422385d30ba2196c330862b0c7618f411a8de51b520144228885d1b1a202428c4d399a3601a42538df1088e34e432f8d3b0d82007c6dd4d3b8baa52ca69cc63b266934b6ba1865b0c76137a690c7890392074c3c093169a37346c2a9846108f234b268dcd211a3534be35f97429a4317149bb4d1b8c3a12bc68d851b09e2) (q (ReplayFast.packedGroup 6 0x27b4a9b88e519d227ba474d3f9290e22522c3c439087a1c9439189c9022a27ca099c8e912321ed46fd87b90b86282c2d789f70e8251444b0816f0b7a27bc2cd8029086e005c35484b9131a0244be087eb1122161c099851f0a363cc26fdd451004a10dc00b843b097612f435480b891d324644748e1a91cb246421b843d11ca25846fd894113ee01842ce8f1891cb27fc3d38e0313da10ec21e84010b461b743b294ef1c091b7635a891909ce10dc47388e510f22304af486dd08ca11cc77a4e1d93fe27bc50196190c9e00a421b8017087a04e48294ce98ad215fc5018941091a27ca386c74308321e9c35a84e70186174c2d18ce9282a1fac343870c91d310dc21d88e90976385e2e185bd1c2d1c3641c887111521c34a2c93f92bd218c43fe4e1793de1c6c50548e99c2e27fc184898d0d061abc50587a711d2022425c8df305820b0c4b082e703c2076ca6a85e313ee51942d0941513b123a64ff8309131a1abc50587a70d06385c21b843b097a166c2d785c50b7a27dc4b089ef02de1d0420088e9024a2502702c73f1c09386e48c8e1b00c2250270dc91913fe380c4f686b509ce030c70b80ef0fb623145d28a029c330fbcaa64e1783ea25020e9c43b087a1d2c0e94dfb8b7237ea701c6cb1c05381e4ec874108a227da702c59113ed380e21c843b01b213826ffd2b10a3649ea6fdc17929a937cea2880b72ecd37c61aa909c9bdf541c7c44ded8afe33ea6f5cb7f0616296a6f2d02706b2431a6f0c35506ae0cfc7dc4dd38b9215126e5d4d32c220ba26e4c7a10b1a37026e2c2bf0829370637f850c9b7b563c2614dbb8dde1bc45edc63b276d020e04184a492f70e6c1c58bda8ce319c433987a092ef25ec48482f912ed36ce0028d109ad735ac187830d149936a67e383431ffd3686356869d0c19366e5f58be307c630126cccaf10616335a6c6c30d1581362e9c0860d0cee0b9a6b6d5ff02562bea652cd6d16152e766528d8b173a0fec6594d8b87c2485a6bdc1b12c3d1346bb684d0972729ac17c8b929af3045c98f4d778bbe17740ed879105cd35be6e692fd105935b6529830b167d35ae5218b0706222c2a6b4cd690db65ada6b4d2710db24a1239bc73721d9356ebc08d5b061e0c345644d5b95de0c2c66a4d59aea64b74b4790649aaf2b6c5f9830b1985354e187831117cd35462008ca69a9f4b2cbce427585320b443369601001209d26a5c52520650bdeb248c6b05ee330a690cd2105ea0bcc5604d2198d60c2c5514c6f8cee3482553c2bf1039232e4658aa705ea0bcc5634aa7954e0c2c6374d458f621bc269fc735216534ee360801e9a730b3403c82c69a5f1e3c3cd86f09a4356e4144807d05d1346633b82c10d61345699693309a230334174449d819e1272685c6a50ddd342633b82c12bcd23761ed88dd054e58e246ec8dd21220acc7bd4d018d8a1baa538cd0114e201945224d0180c601845804cff8e665c022c5c58b120933ee2df87b30bc133de2fe85f50cb5086e168821a99eb0d0c1aa83591fed33be10f82e899db4bfc24c4ceb8e4615c4ba74ce982da0fbc0cc4ce58b42530a593cb272661338e6718a8706222fb2671c30d061e2b2a66ec29f0c3608dc16886d9266d336ebc18a9f17353346293962c9993366c20f842106b20d0c6bc94e11ba533062fe85f50cbd32e63da86a90ddd32de06680f9196b1ed4aa384b90ddd32ae28881351fdd1ca6006872899530c4427392f898af03344cc41c782a21ccc9988383043e0eda078d303026d03ae07581c701e11b8e3d588491096234446086e30e7931363d4816f0b42350a5ddc0c32e4d2ede1db8380975b0f849f3816d2a112ea617780c101d92d96beb94de96c75cac9b44b5fa2064c2c3784b5b850e2d4e03e8c56847308e411d8ea28493092487d4b4d83e250fa5a4c90502292d1eb7181ea968b12f4bd784c482d705ac04b4ae18c765ee256cc3a72da52b465b283a519a915b6568856d0af62d7a568ccfb0aea2d62567c6010bf21972443c5fb0be6196a42ec5c52c3d1eee21187b50d821e8210dc7bb0435210e06f80949063186c6b38518902b008400881308fcb362c6b4841f084253846e44753ad5a3ca40c78f688cc7040428f84f78dee13da2f3c6630bd2179c40a82748cc708442ec87ff0bd64c1413a45d9908608422d6cb0b02462dca2b3c59d11c1142602194a68a0f167c331941d11c113ee449888689db108c36487a0815707ec05581bc894738c41a18e2a89434eac37841818c76115a0bec18102f912562de844783fe177a0e7c1830eae0f520cec39b033901a6363845309bd01460288495106212542d7806900a212540e7878f094613b43da878d0ba6177c0eb81ff0b2e128466f84e9159901a60288495039e1e3c25184ed088e11242d7800f0bbe07642b2806908b5128e2d694fd03b2177a0e7c4950ba617440e795ef19d1073e24a80510ba6174425184fb0e26073c2ee85e50b62076c9738cea839f13ec38984950ba617443d981ce89f7014424a85d30ba213b466d85ad0bba177c3da81ff19ce13a456744edabde1252251c49500a21e44418417d82fa00aa250c4a10a4614842898def0b1637aa250cded0a36149c70b858b1c3d01a602880690c76176224fc397262912562e785d1092a342c2e885cf0fca125468680511992141c034871319ee) (ReplayFast.packedGroup 6 0x26d4a2889b712b127de4d387a913ee02244dd84ef130a33944ac80ad121e0c14a6c893893ef022403889bb09de269c34189f713821ea45118959082607cc4a88ce51365288e4fb85f90c0e13bc30249f793ee4f8c4ac49f789de01c43b584b9004600540c393db01710eee1a0819280e326ec2778985041a268c1dd8c8513ee0a4c03849f7841a5df486349a3841a268c4d289e99e820a5c83549a585260aa47ac49a3841a54521ddc9bb09de26144d3820f0bf2181c1068089134626d435887af060e2b54893916520fe26941dd93e312b227dc1a096d6937713bc4c283f1134d268e4d1945112b1268e2778023002a061c05c84b92a8d13be10689a309de268c3549777145e27040448a2312b2282c4d2816d07b6269c0f989bb109a1fc44f48192937727dc1ed89a7144625640f9979f137528be511875b145d28ee3419776945f27044ac8411136e25444d94a2b8fda211c2134a23a8a2268e4f689a32a0a256250dc20f1407430c1a191e0934727a44d383f303e626d43d789f70852211441c89ed141626940b689a3077e1cfc5014a0b841e083420393ae9347269c1f981f3136a1ebc4fb8429109a1fc44f6820f04164ef418d859b13461ecc5018795070604f40ec85e1127215a4b124a03934e0fcc0f989b50f5e27dc214884d0fe24ef42cd89ed0f66565a4ffc74b0ee926de4d3816f0b4226dc49c49f7934e0e6c49c4501816e14024f9c20d0d5e0b1a4f6c9ed138117363d385cc93db1c544dd49e9824624e24a8c18312a12766226948893ab154ca5b49c987aa0f4433f95d693875ed4af09000934315f4b9a4983af3225d64c1897508ea118c77e498392ea3bb42348eee92eb11c4241847d24bd25c6291851324ed1d4e3a993c292ab3e44927818d20392546107820d0eae0f6249dc1f303e2245a465c8cb1275252e6ab8d531b1a29f2498d5f7084d23ae3d7957a8e0735ac65246dda85a55a2304c06127c115de76485418a823b2a2b3c2bd29e5153e751918108e645d22a0c4611d9d13ee81f8ed889df1aa416342498472092221ec7970ee910ee3ed806110a100a620b816f1a8d005e00b80290e0510e63a68407274510de3ca877487df1d7c92340ab815613ec2b341338f56193c24f4017886e10ec2e184bd002e12ea055c4ef0a9d009635789be802f009400b93e3280a1abc05c4029805204cc21b8439280a37ec05541338b9200a2055d6191e0900a636e8577134228fc4aa83a307de18242a08029086e10f409987ad12a207dc4ba85c10a8a046cae695f907b60f743f189e9109205dc21680ab12620c4417c830b1476270c4c18d3b149209e4475879505ca0cbc96a944a8aef1b7451f895507460fbc2a08437087a04cc3d6895103ee0fc44ba95cd023615da4a4cf5712911d96892907d053e460a36ec6dd026625c44a5952510921f8c38a876492e3252c09987a912a315040148437002e10f40c394ed02625dd23b2c5110a8210dc21e897112a21d942a2857f023628ac0a195f89293449483e829d1ecd1816a2886b08bff033467745f78f6a1bba2bbc5cb0a890fbe21c843d028605041f745418ad210e421e85410ac207642bb972d0f1e17822b5c6b5195115062bb85690c1217dc30285ff0ad625242a08a2b0af6286a2b5c5770ad215042b549998f524f824a2c44d287115ae2b9856b128915de4cc85bd0aee25124ccc5bd0aee26624a8ca230b8225c22bbc5790aee25424dbc3fb29e2526ca92419783e605bc0cb49a9860a02446a149998afa288a4c6d6cd28d6422a4b0c9611ec20aa4897496185260a747ba4941808218846b095b09233202c10e48e582ee0f42456c6211b5d1d9621b843d0b9614fa2c3c0330c36359c10844518c42084210ec63504390fbe4ea8115145d074e341921c826704cc1f79405141504ce1f78a0b004a10dc00b843b0266385c0e980b90d5e12ea0e9c3ef27c6282a099c3ef1416170c651813312320fbc50586af131a02449f1896082670fbc50581d313ee04cc22889b7087610f42c38f6f0b0a3dca2c3ce17026611444db8f7688a30fbc50585c31bf50fbe1f789610eb610dc21d85c51be612f21f7ccb7026626a420e84370876280c2c387a513fe11441f78941115222b446f883b28b6263447281f1123202bc54e84bd0d06166c3b248e588a2280c3d28cb713fe04cc4d4841d0b0e2504466816d11c925062e785d313ee57bc4f6445188a207bc4a04451996e10f421d89d908a227dc0b78a030f4a161c09989a9083a27fc2e788cd11cb23943fb89c9133227ca4e4c439087a04544e48141128132de21d843d0e86381a4ffc133135210e421d86b30d7213644f6499982862502472c133135210e421d80c1018e2464b6189ec826704cc06689ef133223924f7c6c1196d23964f788e5082a263421d89611416100470189ed0bee181421c89ff0d621a24922924b0992494a4f7d46302652396a0281328dbb1c544a845cd8d1255322c8c3750f41150621b843d0a7d130e8b68343211904ce7018437087610f448c89ed02661e5c36089ff1c360c244c68e170b2227dc2e689610a82130c34186af14161e9c3a085a108021b743b245418266385c2e689190d8227fc70189ed005210dc21e8e1d19d25d342a045cd886e385c09986c1087627fc48c8e1b0612263405b84c30d06173450587911c06)))) (q (q (ReplayFast.packedGroup 6 0x173615c87b313fd162603882f903e20ae4107820d275e278c4e88a3702da1eb41c989668a9b1ecca36450180e20be46dc42d381ba0bb4107820d05724ebc4eb8023002a02e4169898a89df13bc1f083eb05da262a277c20f041a0ae49d789d705da15321dec3bd12710bb64f982b885a70fac4d142b980460054280829109de162444b85890572166c48084ef05a6140403895470b9a09c44eb895d13c6279417681f30d6e1a243278ae48b9b17e4303850105221ac42c4890109de0b4c106906b22920aac34489e312de27eca2c950726f51626277850111c201c4280858904e20834277912700e20bb417789168b13140414885f90c0e181428080711202275c176820d19090ae60388501120216244eb82ed057213bc2e2918e8b1313bc2808071041a09c48a285cd0b1245222e6c20d0a0213bc038827120d60aac48742b9920213bc2808071041a0ae44af895d05da51f215cc2b9120213bc169850100e2083436b89d704e205b4a2d906b228a210441f88390fe2208c46f97c10b9a245c4fd93d113d651cc15589a50972452236bc6d709de286a36bc50100e20bb41068c850a0213bc2c4c4b913450ae648084ef05a61404038820d0b12244428082d309de24042c48071041a0ae44eb827111fe451447284b912b11626038895f12da2574176874104e2544c0b881c3108220fc41c896f10c6208c422858928e61b5c247849d12c524464fa89e10f520bb4138891118c20adc83542b982de13bc169850100e208343d482ed03e6350c15c93d2921f1a0c6424901841a13bc280820b11ca243c480895989de1404106895920d645241558c8492b301c4280820d05a23212487c20f041a0f440eb83d30f1a5282472c4ef13461402277c2d30a020a44107820d07f2100c27788e512bd0b4e280820f041a281c16983df07ee279c472897285a71404038820f041a0b4c4f38271226a0d0c83542d38a0201c450382ed041a449c4ac8385140e140403882ed041e08341e8817712e607cc213884d12a228d42e7890f13a605a4503897303e601c420e8027041600544a981310282048c0ea82d31fa525662808071140e0bb4107820d12f209c44f3895107a2243c0bb8a3502d2274c4b985cf03e60e1c4ac884d084d25e6503820d226e28f41d4895292d31684a78496780e20304216884d083a25340a081d500a21822165c84b118221343ed8071041a2cf4165946892b71cfc3a0874328852566038841d041e082c10683872396442489b836105a6075236bc7a92ef24dec4834501841e08344ac8501133e259c36b83fb07a205dc4ab450192b2009c00a89690a0225cc1f9813112a6048c4ad496987ea259e49c820d00e2083c10592d3068641ac168905c92b701c4105820d1fc23f6c1688fd292b3281c38a8a00927301c4107820b041a44d48b282d12209244e0288dde8daf1b5c4c5490f841e082c10683d307a21e54b7c4901a1ee417414f911491ff01c4105820d04e20fb487b48e1815a268a463cacf20c50b2e34182ca915741fc87e823b1d49225e05c89a28ff3022451d47f3816e5dda1b1c3bd06c20d8c455470daf7e103236ec917122a0f8448346d787c626222b5c1f90f5e1b722a6c54d12ae0f844c4454d87be0fdc4ae450799fe1602246c57d091913be4c58a0707da275a20dc1f90ad502ae1f1977880e301c4105820d2a9e0b8c05585c5028f076c3c885e2815701c4aa78791041a082c17181db0bc601c4b31954f0416534c106933f05c602ec0ed879b29ee13bc10781e10f2e0f640f287910d66182c013801d004600542cd85e50ad24ffc2d7850d118e243c489854d011202e425c8291058e0f6c0558a19145a277c47f89690e1a28a2055c0712cc6553c10594d3041a4cfc17180bb03b61e6ca7b84ef041e07843cb83d90d6602ac4f0841b12b902ae14885d300e2598caa7820b29a6083499f82e30176076c3cd94f709de1acc20c80ab12e628e44e98a3503e205b427385070e4e051c3a287f90dae22aa055c4190ba601c4aa7879b29ee083410582e301761acc99f8743015628745108967139a05c43d381f1299502ae038954f0f3653dc105820d267e02ac480896d14621c360f8870c815723840558171112e256c3f99548922724bc4898915124a247c0558920921f285c4e58a0d141e276c0558a108a9b243c2a6895b12ba25b44b380ab12e515362a689e1083727144ee89e313ce106c39387a7279115362fc8607041a24e434186b1058a0f6c28389d1146228e40558a208a0f07c42a68a250a0e28d22a6c16d083207c42e987430f4e386447388df10f20754454854d2bd124e610692e12eee26544cf8987132202ae39380aa921f286438d8a2c918f1e6cbaf44ef8f2254d435985f9041615a42bf974320c6099c4bf897d12125cf44bc407180e215a43c489ec80e3269c4ac893913da01c42778985280a243c04888c7136a13a47b848c793da501448785c300e213bc4c2801d0bf2180410680150d4a06941e688c7089213942bf89ab08ba5f524d3d3e313d924e64f6807109de26144d3820d060e3d3c35289b480e324e403884ef136e26ec4d98951082526ee2778015004626dca0280b8936f4f8c056890f127227044d98939137613bc4c289a728a257bc4da89ab0d1215aa49cc9a703ee24e24d9c9c1136613bc4c289f70d12) (ReplayFast.packedGroup 6 0x18243d38951077201c435b86cf03960f6c20e8291057224ec006891b124a245c2e980c702de1d042d093d3085623a4343884d108a218c43c932911524e34a1c94730c620232006c95103960f6c00685a113ea25c4508400d80e203043d3895107721adc0e583db001a23ec4f589f512b6174c0b788e90922013caf4812129e224fa090c7a700e21adc0e583db083a1fac3f89329112222a4473936b271a18c498c808d8df6081a027c16f00e203040e583db083a0804439887b10ee1fb444988270fee1e2c0908199271a1c5416b804f0c660d9404686fb0a961ca2006c07101821e9c35b81cb07b60804bbf95512ef21a14045808d109a21143f887db10f24ca4090885126d60b5c025937f102e003421895e911f925de4c489511329253603089368b77072c1ed807113d6281c204840b13ae262c13896db28e6123c41085bb107654444fa43bb932e25dc179891682d35efc0b48f3b07763d92304c6091299278e69d8cb8932f01c416782f512ed253610782bb214118260e58997081601c4a28894d124e28e415c89fb01821ea41cd8608932f51444938a13132e27ec4f18089145d278e0389451132e249c177894d039617e4303820d25c21ac420489e304e201847494a3189ca284a517c07101820bbc0e583db284e51a43d487d314724ca4204947304e2278a40cc5b902f22062516c6230d6128a602c960c944b27740dc477f810a1a0414540ed81da1dfca3f87d2903307ec40c4345868a4252511c0d7005528869a68a1d8ef65f5a50dc55f29be1cac1974a198c0217e432f49ff9e3e49fc23c92a893ef2c9cbeb911a8fbb07d403087dd174927ce023810d0a6a04da31fc63f2f55005e00b8d8a93db005c6d049e7802e535a3a7c0170e9d1ef600b87bc82fb005c0be44a1802e12824f0c0172f75277e00b949093bb005ca4749db802e5b524e9c0172875274600b978a8d87005c36149cf802e52fa4e6c0172a7909f600b827c9397005ca2249c5802e4e024e0c0172a3926ee00b93c6936f005c9d549b5802e39124d9c017245d26ae00b92f2934f005c97a402b802e00aa306c0170c19268e4d182931ebd268e83882971e8d267e36c930093371d74348499385ba0b24666499185520aac7cf4987868a41ea4c2d6031cfd25fe0fb966e85ab0b5425f497d8b2a2d124bcc7970de125ce0f187a08ad70c442b5497186225dba055c7a90155250629089708a2b14544a0496f87f6313211cc237047125b63d58cea92d701046ae44ef89de3a3a2e8c7ad0ba116c603c85b08a03182c2804451808211424b3c6c119dd257e30e8cd092bb07e4ab4456780f2159a028c0511ae525660288dbe92af01446f4493d80a234ca49cc0511c2524460288e0e921f01446d5490180a2374247fc0511bad23960288db091c301446ca48df80a23552468c0511c29225e0288e00907f0144704482580a237da411c0511c191dde00b82cf00e24f1236ec5732e411b5e2b9932e8c0b0e1497145d187522ad22e6c1ef157106760fb819c8b6355bc1b5458987524a3a280c72d12d5081e103937889df094488844d387ba2a7a1dec39709a5069635281a486c707ccbb8436187225a8a176c7ad2e510b5626285b909490916124905920fa091473442d3a81a421a165c6190d150ae603882b905f20bf44fd42b999f201c214dcf5505363cea0e5c1cb27c60ae20e5c2b9280a0b2c0e58023002a0bb444b89568597083c10682b9275e072c4ae83dd12bd072e17681ca8577009c00a81308547048c48141cb8396083c10682b9275e008c00a82a312161b7444b42a3a80a0ae20e5c4ef01ba083c10682b9275e008c00a82ed01720b5417681cb05a613bc151816f0b9e07c4107820d05724ebc165820f04160aec4c38cff1326050c49b42bb828224da151c0dd0046005414880b90545072e0e582d309de0374011801505da02e415c836105462654352854c854707c403880c1041a024415182ba86c30ae4107820d275e0b564d18988859701c417c80c1083a1f140ea8845104a5de43bf87ad05aa2794138899a839701c416982f909de07c406082b9041e08349d7841d0416072c67f82cb06c6278c514816d0ba20ef43e2884506c10ef6107820b19fe28a40a1894c86c7083c03882f903e2030415c87b3041a4ebc20e87af27ca2124422850111a24ca49b583630f8a05b44f083938e9616c43ba436380e21adc107820b19fe083415c93af083a04f41bd8383070a1c7c45483bd13ca083c10682b9275e0d8a165c20f0416072c67f807105a60be427781f101820ae410693af083a173c0b782cb0d6e1ebc9f28849109a211446881d5027a0dec1c183850e3e22a43a289e506c733ac4ef42cb80e20be41658361aef21eb451b42cb841e083415c93af13c601c442288392a260bb44cb41cb80e20b4c17c84ef03e20304107820d05724ebc20e820b0b12173c0b782cb13c6274451b87450f5a0e4c3929779109a072c0ea836121f90b2e0b785cf00e20be40f880c1041e083415c93af083a4f9442681d5059627140a0893c859701c417c86b727ca211499488db26d620e43d785cf01821074a898f8906c6261c27482ca8b130b4c27782b90b1214042e1807103e213bc17c93e5108a4ca49b587af0d6e0ae43d9820f041a4ebc20e85cd146627844e7872504e222a44ca873f0eed)) (q (ReplayFast.packedGroup 6 0x5304021819f13924b0c14297ce924f0a4446e8079055e0a9c6d181d903b64bb41a4c3491f9924961488300923f247c48dc91b054e0a5415782ad20d242d4a058f3e9243042c015491fae260e8cb8a491ba14a0a4c15582a9226e481ca058f80922f0d644c34915922a04a40958a40922b293c0918a66921b55548dd490b93661dc2484c6b51905241e3a7867c850b0c8c142802a92073e8464391ba91fb5cac32d48fb8cae0a8a47cc0a50982021416448f78f1e1e6c37747efa1c6436c86f90710b0a1fba479cd270ae2332a473c3810c72196a463cc97235d2316854910d046e45d245ec6c505d217dc60948a786b242d2452cdf90a31224e30d934f26be0842406d5710a5e40322d2c5a5113e22da279c2a909e51f2e14892e1101a4e1a2f4c2a9112513ce44985e90f9512669af899a80174c2443f8499001613ca449c0e310d300e46d288688f97038c03787cb10d121de2de854290e71b644cd48698072362242fc34f1f6d210e335932690771d748df4827944e0a2a303c6bb0c0d2086870834323e10b4eb6282d2902f50ac04489a3210e0a74896480daa7e56923fcc35920391fcea3a832e8cfb19f4252458f8b1e25ca3b1c7630d211fbe30b875d009d165e3a7859686731bdc19c47eda10a424482c908d211208141b245efa65a4fb499c43658c2e19ac21985850dee229c2f788690f860d923eec4c92b9105fe0bf802a89170d646d4444d889a50cc42f848a8fab00bc421455d8aba52aa3c5d2c1206d0bf635b82fd17490f4eb1883d2868b33d41a28fbc8e534e8433b84be8df70a040bf945d05cd1b861e1932c8bc31ecc2e185e08d43045c3838d868a1f54e40a4850e8297158c0a581368d0f2e5c28b852720591a161c2952f2c5e520a337c1f307e628ac1b1465d9452116a04ac6d90815000e0058003012918de3bf93ec8c671b4c9a44631a6be4d3a304c5fd0c11182e31a88a48c1317d432e421b88660814039821a8c0f1a6437745f98a7a57422ddc0e12db113f6130880c89ef003ca64445f853e32b221dc0ad016e304a205c2ab049a161a204c36d07650eee1b694e0875f16145de43658932002c27b42f18cda1f02060c1f701810b5e28687470ee90aee3d894a88573428c1ac900285471a64350860c82d34d34a6f40718c6e1894bc7845b09fa577200eca1b02961582006c00d003a1afc151807114321bc2038c2a3041e082c3c780712a1605a2038c071059e0eea151c2a307622432151c20b041e33fc15182670c9600740e583db0572245c4958903124215f462e42b983960f6c15c8061127e253c4a381f90e4615c41af42b98396083c01380151bfa04c40d994b085470e1448642719e7e0d0c7be420186b23fd20f6c74b2ca903060a195cc811b05bc4b4401d8416023400e88c71211023604680c1129d074e67f83b0811b007404641c38aea5c7a046c2b9076e070c1d1808c8387082c463893481830ae403080c0833345a41a1908683273cec1a18f6482d30ebc1c4808c82c313a447540c1841e0482046c20f004741f41a19162801b0034011808d0181048673483431d41030627289ea811b008c046800d1462514401180c1001a1ed403882f9004e0054272816102722834095812082c316f42ee8943142a15fc2e88a0e8243083c04540c18046003427289628047048448d8023123e072c1ed87812d12240c2bf81ed122e24ac49087ad2de60ea40b04023811a249c35285110f6217e40118607002a170c22484bb094a1d2c3b8408d801a13a4271891a809f32b497f957e801b01c400680c10c120bf435b804f127e1f74500404f80e20bf40e583db0f5e5de44b8884d0876250a00ec5f90416180432d8266801b003430486cf039601c4483891b003a24bc204840b057216ec48a890b04e2070cb6d873f0e8a123c9fd8924803b1b3c15c80710d6e072c1ed8917003a242c34492f903ee240a00ec91700e21adc00e884b11822cf434187f2803b5494481400d8c12003400e891b122a013c0468121925e1c54495408d82da23dc0c380710d6e1b3c0e583db041e08043ad82b91276245c15d8c830f5e507c21582a30c22213442287f110f24ca40c99479287251cc337862d00da1f0401c831f1f71013e0b680710d6e072c1ed82f127aa09c449794730f662084994883b117a0f043be873f0e8a1b8449286832ca90076304800d003a07c403880c105fa013c046894d01dd023603886b70c1617e430386010fb623145d2899c809f07c403882fd0d6e02445a68ba90fb623145d289e4803b01c430482fd001a061c107801d0416180402789d713d60aec0468fdd0636271c67f845f13e211347f2408d824624fa027c07101820bf435b81cb07b6013a045cfdd06863eda027d77f0ff25542006c60903960f6c006804f0116282c5038971142d022e304800d009e072c1ed808b131e25c44c5408b8c12003402781f100e20bf44a881cb07b602445d487d50fda022c51a816f0326048c4a9408b8046061c00a80b903960f6c107820d02d1013e0c386cf03960f6c0388023041a005449784070172242c15c891703a6507a006c6090f4e25441dc80710d6e072c1ed800d011a0bf406081f126ca263c47c89770ba605bc3a085a10fde23a4045804f2bd224dc09094f0811b1e9c0e583db00e2249448587410b421a2445f88f2801b) (q (ReplayFast.packedGroup 6 0x2c15680f903760a541578e6f217a11e423690b7123642e214ac63d1d02439c23c93530cb506ee00b80f912a60abc4a740178016005c15681bb052a1b9c49b42958376188c00b82ad00160a4414a82e52ef65d2a14ac623124e56ca0ddc2ad096e03e44b1417383c2076c0dd4017855a12dc07c800b128e188c31e82990dce250cb2f86e700161b04211863d03960a8ca3a86ff055a1a94b118623096e03e4148829512d2005c05981e103b6014c16d802b28ee41cc0b98c2692d30ab400586c12c460a44a608de085330a644a34963adda258c7388485219d258e23b84791cfd251e15684b7001612c43bd97d71e09005e36081cb2782005c684817728ed250e0e580cd1286005a497c92f07f20fdc5da49438d824f7c89d94771a1124be66384031741247e1a88fc2904f59041fb83f916ed0ab6413891f055a03e4b1c800b1e8e250c7a18e2b128e11b44978f44928f03e448f82ad104e38ac7a3963908da2b847a2494381f2247c1568f4708f238aa413c0f9104d247e07c9639123e188c4a1867703960a4485e8e6f08f211b44a390b721721ac4259863b0f6625464d98774928f03e4b1c800b217a11e423690b7217224be25489258ef65b8248fc0f9218a03e449542a7a176251c6c940f9923e0aac15380f91249247e15380f90556247a48dc4ab14390d260a981ea82b30d8455940f9801603e40ac834912361b9c4978937a61e076ca50492f8dce188c68486c10cee072c31e860d28ee075ca5047c786b240121a4c00b02b21b0407c867705520a9c0e58291126e4efcbe6930f29a63d4c14081e1046e246c31186e7069251dc30686390c761f1cbd7892f14f60c145f2493780160a9c1548f911c6a11e42368f8b1f1a12a450e491b801605641d7c6c127b10566005829102b2033448d8299054e0ebc25b9286875f002cb57815886530ca4306415981f219dc153800b0522056425b83af126e4a1a49fc2e903b64ffa49dd2411dc2119c91b43af8532056425b82a7250d056607c867700160a440ac83af126f188c3588927a7fe076c48dc00505d10ebe0ac829104ce58f20acc2a9054e05647c982998c465d620acc2a9054e002c0ac8f8b09523e443bd97d708d63e320acc2a9054e11fc71a40f9854e0a4c493400b92a224ec07c829102b258e40058295055e41e43bf95d700f243742fd867f1d020a6424e96ab21a212d405693070c0e43cca5287b108da120c86c90ef08ae55c42a98fcd075e43aa14cc00b055e056407c963905220a5483c8e8112a25aa448d90d0801703e40ac963912a21b3c14890c7053241ac3bf95d7217619942fd85f31cde24dc24e965d216e011425a8449218642f4288846d090642e486084570a5e152485f86170eba1614345800b116124de07c81592c720a44863829920d639bc4a8965d216e246e02284b529621a520acc0f91236502c25b9635127e056449b44e18396138249bc0f9123612dca05893f17fa58d248dc951127603e41488943126e246c07b830092a325444b14159852a05624b1c93b01f20a44b1c8969052a0abc4b1907892d303e4b1c893b0522431c14c906b12c7221caeb4951927603e43118963052a2544a0584b71cce24fc233895b20dd258e49d862301f239bc4a8940b096e24fc23390b912b718ec32d4951852203dc609493b81f224ec4a882af12a743d4740848521cd254607c894f925643124a6ce6708da41ba4a3d0bb099242e21d7c18f0ec20eba4a1c9e9052a0ab479c493b81f224eca0584b72c6a24fc23b90c5052a41da49fd0b7052a41b249dc0f9104f209c49582ad1e8e1214715492ba17a12147374827a18a0ab47a640f9904e03e415382ab124b3bac9298479090648fc92c957106b2409a07cc2a701f203dca058293124903e641382ab054e03e47759253090611e492c923f2ae2379207cc82705260a9c07c82910602304c130891b124f2694492ce97096e249c89f491b8dca207433b8c6f01020d22413c82705560a9c48d940b123f494c92e84851dd5246e41382ab05260a9c48d9148904f0a9c1548f931f220a9c15484851c690a161b6958481f3247c13182911256249441380f90509209e49580f905562494a058eeb127e209c1318291281624ea413c29100f2209a49fc92b124a502c13686ed0605249607b8291125603e4492826d04c624fc49b9639050b39bc85e847908da42dc14290b8927f0a4449b82ab05523e547758291126e24ee929847908da48fc9228285808a016c14249378c7a072c40e86770c46006404082890c1a4b343a883d4926b5144609492f9f1e3e342648f90850b575c03c85fb050a0a1a495c0f9125641ac14c8297218e3d0425b965e925703e414982ab134a452425b913f1d2e11e48a1492788f258d248dd147096e44fc23b963489c327041eb40f9855a0a5415380f91e720abc83c9071096e41b40acc4791ccd03e614884e102b2207403e940b01f113864928d8f0522056433b8289103a0204002826d0693072c32b86230dce51dc3064159923e0a4446e8079050e575c2fd836b12360a9c157877f02b2098c27080430691138615782a721ba23742128291050a032c112805b09c2436487384c9197a324c1cb8b38850b072c015823302f60c8c4e441598522237403c82872bae17ec15782a71b46246c0e582631d02249c55081591f9a) (ReplayFast.packedGroup 6 0x6e43964153835a0a4c08140f981f225dc14883010606040c37286e7001a002c17784b302a651d4a5885e3146e075c1ec872d8d4a104a177c97705220c041818aa115a615f41a481030dca1b9c006800b02a611344c7858129620bba226c6e50dce17142de8a3728f61602177ca3728f5054e4bb829106020c0c559810281f325dc148830106062a84569857d0692195c08186e50dce188c006864b00160f6c6be83c90cee2074a2a82ff143a1dfc30680190042159426e86ff28f61c7c39685810b1203e40a981eb0bae151421f86a512a60bbc0308c5518d21134636495395862afc56587a50db90d261818657035a040c37286e70c4625dc006800b0522332454f89530cee2074a2a82ff143a1834008801900421594a3d872d069204c254fccc9035a040c4bb83030522254c37286e70c46003433b881d05fe1dfc30680110032137437f938f130613b6ada84b30a8506b60d68aad0606040c373862300164edc9d68639153e13b20d6c291001625dc0818303155a108c25c86e72962178c0d686a51b892ace00688fa955b040c1488977096e002c0448aad2ce61472556c29112ee0c0c18081030dce002c25c940b0bc606b632b86e50dce00340eb81ad146e1a94151841328ea0f6254fc567267d2a7625c97da946b07941b982e882070c0c0818a350cc129260308a84946737f424584832141140e2d794168557140c33c410380160a445198f4f14920014181810304c20ba406880d529a64e3c0f28a3512ee0034443828d153a0aaa519c00b14920a4400283030206098417282e903ca28d44bb88872bce28cc0068a9d8c4a0a0e14183b09467292414880050606040c13082e5001628d444395e7078625dc17480d529a64e3cb1195db1465040e51a89771492098c109821f0205299e1e1832d0c06579a141c2830786293e3988382949328d44bb8d8e947f1bf47364a3d9cda11e48534a3b82ee103a51cc00f271d28de32c86570f2a276c2b28412941b28341314a358522285600285f68eab07ec2094751942a1ee2379c3d90ea21d52155c2ab0de528ce7e0972308ce37f2506c63d2f9d1dae31197b92e561dac3b397a6933b03244e54977aa3625da459cd7926611e7631d97d28acb107c3d088b31339079e3ce81e70ac927fe15189d7934651ea4e3c9ff138e3be423a8f14938f11f4241927292e725cc76484751d9d25ce23e848324150cd6907922108f23b4a155c97308ce28344b9846722560aac7d14297938e275c230881685270a446be8a3305260a5c19a4a339afe0aa46a449df813a277a50ec67f14391d5e3ab964a938f271c14982a91eb928c63d886ea81f32a8407c8ad294331aac34d873086070c0c50c86ec945f1ed43754a2ba66252da4ebc9d705260aa47ad4a1d87960a2250dc6ff2721286618186a500160a4420a94510605285e1ec8412942b1ec420a49798f1a25e2509d5ff1ada2d52508cd15263d283e514845c92b71ecc3d0430392b6363c18180f6941b0aa4b5f443babb2116a181c43b12b6363c181913b04ce09b41d88a0f06da089c1098d1f00160a4450691532f7e4b040fd840c941b0a4413682670016159c3d98a0c941f002c1488a0e88770a444ad843b0015283e3b3876b141b084c68f8375000a1e8221dc43b0829262e3b4898a94171cc43d04a0780a608c24f2c9e529f611fc58f49e980c22a0a4adc95b13d21ed49e54a019e3e49fc23f92b692b70a44b78963d280a0a44b78895b2c7927ee02392fa93eb0a4420a49f184260d824f4c9e92de20a4435294052c7927ae16d838293d3002c14884152de20ebca31963c93cb3e5c7ce84731c6d00760e0801c93af327c83649c79e8a0a5c83749c18a561a1a4d2c0e301ca38ac1498e2c934719cc4cec7510c19265ea3d872f0c19122e6d4848b2e492656a28841493230f2c207498f8dfe15123aac7550c1916dead285b709890446088939093171db43d04989836a1a524c3d5192b49119623290331cc2119c81c4465930e11fc2328e56930f395423990288e631cc4396860c92ef0a44b43800a92e72644b6749698a5614a494141599f0e0aa4855410385223564081965302b1256e148895b00150c26b918dfd08fe27e20acc57d02b20c24b35952b02822b1c41a87e72665258663782e492b7518c20a413b82762d124a9c9611e960a5c83a4309955a0c2464c430786863dfa182c0e301ca128a0acc00b07b60c1418381588693543c0d481a106910f261e480812b71251e3b3876b0f4124ee49d89471dba118476d494788da11e491a49379c663e0c2338f848abb01642ae492783ba07a407d40db81f607a4960407d80fa036a492c53709810abe1578ee9124a3b82157c2af248611b492842af855e249623584851db9246e9028ec7090a47fa157c47324810ab67d88e3f1f350a660ed946e837706ec7c8429580f2272414341bb81c6037c770410383760c1c08141bb949a0c2459f40f9a8820ea41cb82ef18a9005e1098d1f28ea0de4338860c80170a640dd800b052a03e4b328267002e0abc737847908da42dc85c862512b5005e00b80f91d0211e4236935312b6436214cc01701f2571a005c00b03760a446d941bb83760a5600b86ed055a03e40058299055e39bc85e847908da42dc14a90b885331bb474090e708f211b486890d9052b12ac49241bb802e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c743898b14953f10843da81ff2a8a446c39993310afe0454105863d279e241438386590e9e26dc3d04a17a84a4e3a4efc46d2411029e3fc826d13be1fe413280a7002e2f1c5808bcd163e285c36293d8942f2ae400b87f9014e2f1c1d481f71a5e45e4216918110921f8cbad8381178a0504b3f4997932e1e823fcc7f9142e0984bb94a178ff2277eaa381ff13de1ed49e7863d16211fe6a0287f9076e195c00b83b10842551c0ff80f7096a4b04bc696830396277c462893a93bf4b9404e913919fd231656a95cf18691fe6aa387b516210f1e11c907d1cda090482d42498d82440a11cc249047209341258e8486070f1c196421595422a7c18140a7842a108400b80a70d7a1b140ff80f7142e1e2a1c7d61d206d029e65a80f6813b0274053802a85271fe485e4247878e57f210ac235002e091c1c489df05260014aa389ef0f6a17dc6dd84b3261608d460c83b518160854887838f11890a4e11a8389048e005c1da82931d45277e4ef8aaf800a4f624efc2350712091c00b8235076a30cc3299180871f118488542eb829e277a123d405046a0ed4a2880172a8a27bc3da856916be091c325838f05e60bac60a8b79180e07cc557438f846a005c1c783b513de1ed45af944e9623005c37686f10d8a12cc995438f874a0e3c5884ad395a6310a58fc7ad0f52314a572d541015a4bc256ac3f507e62e2a12ecee524ae1214926425395aa094c86282511dd1094e129825d1cdd2b5690290a504aa3b1a569cc3316362e24bb08c52959f11c49204ab98ad25512386c70d082927d623690c8872b0e54619838f1841250e4a18c33074a2c6a4a1c3a718111386109822d07d7347c9ce436b99fe4d3408a4293ad2e2c4a0b4c16919fd005e00b86a501ee005c00584b7206e005c07b89f50526250ca05836b124e44ec31d92c109c207ec1f549438dce188c9df863d12850dae4fa800b1d4a03dc00b84b706d646122c9c4731ced05f60be8592933b077c04389aa81eb02b40fd92e919164bc407a926713392ad62438ea88d0b1a14a964ab3af965f4c30643a1873e0e641d08b40955b554c2c0472f8e5e192228ad17322ee45fc8b1917b0a2a41f2550d1a72332118c8da4a3da1020d0c8b349f581ee02b451e89f4953f11d42349194947b1a9400bc0170dd928de95d8a35946a121423c9212946b3b2423b8ed6942f12d4aa3475587861d545ad49d7890a39ca4d2c46b08da39fa3a8d28d0ea24a4c2428f068ea311ac2368f248807100c86990e108e239da00bc0170ea226924e5cef908da49a24d2c00b05a622042368479118e4e6c1a4c00b06911d4600b8a27052203dcaeb93bf275a1894a318751001626944e58479230a420415a91a29397002c7348eb7056a3a924d2c00b2931100eb8e848308d239ca1f6c047089214f426043eb87d6100c5cd83ed174d26467198e6d056e3b624c7d17120fa0ad48c14977a30a11f47524953801635346e182b71b0124de5b28cfe923f2c1c1ce8b0c91bb4644752847f23090d261a491a29103002ca33481da0fe464412a8ea48ecb00649c7440387be0fe45cf43eb87ee100c1f58ca686d711e48c54017802e0a4e376829301ed040e1ac8fe0802f005c07b84b70cae249c00581ff0f15005e148801704c24efc1b5800b190a040c07b449d9cd211e4840401781ee0dac0e5826d04c6196432b849d096e1b9c37289432eb61d9400b869903591d960059585206d1276136865704c603dc1b5800b0eca0a44642807922fa1bbc3d8881d09561274beb88811cd2420c23690869103002c15a8eb7237611b48d7481d8426347c005878b03f60aca3b2d18b1d4a1d9423c91848ecb12ac24e97d708da461a159c3f107fa0ffc5d342a18016525a14dc00b0eca0a6c15982a120cd0a6e005829a852f0a446be82968ecb002ca8a472d801645c47b382b320f91a5e34b869f1366282a1bfc00b11ba41fc7b482b723250dae07b8291015a5a1a1a4c00b19350c0e8ce846123510bbe005876485531ec434f84a0852f002c6d695171a990a4e25b800b265506b61bf81ad0f1e1e6c975410386d617da07cc34f123d002e07c8303020625dc00582911b1e108c3b542839102576a140d72f03ca13720d6c73106fd05660a095792a5503e6081800b01f206b418186e70522056417793b127825b840ed967b052d056607c81ad060625dc39683030206002c07c86e50c4625dc006829105060a441818977001a040c07c86570c4619dc3068293069206b41318281043e55c45998159126e0aa451e428185220c0c4bb800d020603e432b86230cee1834149800b07920d240d682630442260c02395b50d4a105420781a90502272a1a4c0f902060c0c311800b05220d2417793ad267d0d2607c8977060606b41a4872da67e098410f88171eae2694a20444d83b6178a1a4c291060625dc006810301f2195c31186770c1a0a4c37384230dca51d4baa428384c228d4141896085df0bbc3b3899085df108c151c6e72c4e4eda149c4230dca1b9c31196e101b253444eb979a83c7525423c949508da40a428f926082a75f4424540f992ee0c0c148830115a606b4081800d00162a842be834901f255c4149815303c6195c37286e70d4a0a8ca3a85e32962075c51b8a1683c71dfc25e4153889a23ea07cc291035a040c00580f903c6077420f81530966) (ReplayFast.packedGroup 6 0x22be05a8048904f1894aac44998c36126410847558cd6161a177d70f030102e6177866101721a145e68bcb0c9e1d52177c2ef085a02e413f8a71155e3a8a177c7b5085a0bbc05c8623275a179413f8a7103b62df475142ef85de1a1405c8bcd04fe2c042be8ce88eab2f3413f8b010afa48b2396c651189d0bbe33087b50dde02e42168a71000a09fc751415ba74251dc9c340b985de002c39680b902b629cc5b183a112910bbe05c800b0c4619849f593b7275a1ed46dd86390bca5f6c0ec8381071212cc818415b904e2a745fe40b9801602e40ad8f7925be121c699415b8172002c5f2872d0cc2289c3da815b0c4a4b849d6865f2c4e0f2cbe68a1c82b7002c58f40b980161cb4177815b05de33e4342804500f22f9405c898903fe5d6cb4d88af22764d2c1c4875506f64b146cb4cf985de29ca4c6c85d08290bbe33087b519f217920adc685131a2ddc440815b05dd33e60fe8789082902e603c80b893131bb48c0918322f21b4c3028c0081732624b0f80b896c72d8c65ec7b30ede17725b1c6272b66263e25997da904f12dc5394643afae190a396c85d0e591ceea2886608e5b1e2439686850016209c8c8918d1d4a45c40adc73b02b62c32396c98f16c61b9c2ee84b90e59263e1d0898e996f33e48e84cb5997a32d2652d2cf196e32921e3c5851059094626f80d7280509168438ead04a245e211cc245078e08e4a1e48e3a6fa238c8bc4d498e620e02321d11b08ae585c32183809a8f5e546a38f1d08ee3bca6a3c48508f249f26a1ce7b08e6435269bca43150a0ea453c4d339d6e39a415b8e2e9a434fb44824d1580165ef25c6c1f7171934061aa91fe960b42d41ac8343202a2f748ec497b92f62c1267cc343215533ae961940299d333a47694645a96e158698f92270abe158432296c888c711f42318eca99d329c45e6842d2d0a19849164ce5961a193c5854cd59daa1d7476c4cd1867641ea666c0cd05fd32f61a7834b21811f1e3e390a4996f0d3c83f4cb5a15e0d549004ca9821e0cc24c7c00b131d329696791708e5b0e843964ca38d8613621a0c34123b52cae3018b2a993f5a6c29c93da993716f42624c998b92131264bd1e72199324e1a191ea990f1be484d4c8586864792641c36f078a07aa636c355067e425a1a2cde1068931a661683fb170516de2db84be9137072c0d7889a98c310b46d98bc298bb1b4c8e34c558da63fca587c331161e57f2594c3571f6d2c6eb038b1b16520bcc59f4c49a47e1d7491d4be588420e246db4b7dac7a4c3c18046878686475a2ccc5990a521a1a58dc30d27b92c165828387160d2c5e5be8be48ae315c46248b1a8ae315c42be8b1692f70e7c4bd4c0b8592302c1664c2398463f9242fc85f20fa0d647ef4b5f96be4492629d2e107860dfa626c6af05920b34203958e984f41f47ef834122c5217e1a8885e98470d648414c21a10a0d647f34c1b867e0d5484d4917922e423a1d0c3a1123f247c1cd83a317d5302e13c84108207040c83f46a789b61364a8c81db03ca1a9a604caad0661301e1ac8fe897fb1e245b1491786b23fc2045c91701152ace9f48ab296fb194c5be8cd497cb2df45f447858f0a514a505c42114152b669278fa9031641021cac3952b951ca62fd85f30e512b46b268ad915a12f4e93e852b209d0bde17b905e978f14a47f44bc58b7a151a281c50309892ef630a96d8976b2ed48ce8527237d2ed62918521233d2ea614b894705352cae2fa86b08c0b1814595873523012e8636184de973f27141744b97a9fe273a5bec6510c9e2faa48cd08320b2246442941c38f5a070a436c73113a520b6416886d2afd231e00588c68c67184431941c38752070a4cfc00b133d00a60f9802896ef002c69b4a6787e22df2462c2b31189262615e898891f70af453342fd89d20bf200bc01711f5117e30d845e93cf553c4f34b65801634025afc03b2b592d6e0058c84969b002caf54b4580164d5213ecb3d04f926d659e89b4862f002c18b431580160c52181c70506051bee06886fa92d7002c4b543c9857e0f2200bc01700192cf6b31800c87d7084c1f540298b9e00a259cc1f72b990c4e005831293431ebc4d04b278c3235ba4d4c3f7135120c615b88308ffb10cc3fe4b1fa85244ca4a1c3ab159109fe4a1959a82f705ec13f4b11a4fe433488c926d19ba45322dacd210b691ca6301872895ab42041ac8fe28b6b16d45f340f981f2552a2daca7d05f22f4a252c4bf094a16d426245b186aa0cfc84f40778b6201dc1634ad385922ab41474ab99d9e09348554aad85920f0c1664aa197ea2f9c1d48b0893a75d1c4e94a9f874633124f7c39d07362d5a4e0c471241126ee9078ed308ce48624d3c6ff0ac50f5e203828e84ff072c13f83d68ff347ec8ff846123f91f866c49481269d0ca60f9832887ab0cac282832c86531ea43f0419ba936066a13fc27f06520f52269c4d31aa11b164d3856281030204147459993824eec3434017802e02bc2cc469f849a43c2216d419002d0bb6b34963e814f1a7c3d889bb136651ea00bd40513de1fe400b80a7157255140ff87b528a2554c5569407142e2a7cb498ad305da5c2c61a42ed802e1ed4aa98ab90ff251440539545155a07fca038a17153e5a4c569864b163e2a840fb8ad505da236407b884f196a1b142164ad598462dec62d8c1a9543)) (q (ReplayFast.packedGroup 6 0xa441c297030ea6099c32d93990c7613642b54a65a322462c2428ea4919f38143578a65057e233a6f4d6150706099c32d85fd03fa2b36a7481b8919f233c1334a6582f6020425997030d5e12dc254800d0c4e299432d82c50bfa18ec6518de90376358467887150b75299670282668e232b6c2718acc8b772b5c2718af08ad715ac2dd81bb230e462c8c484c914c916ee7038cf10ec21c447bb908d0b763aca703c761236d3816130817b1c074b54700c9f9214212146fe4d99a5aa0d124aace931eaa0384896494d929a41c20c8c19112a9338e6718d99180537fe94f851f208137ee75980e11eed37de826851f256105ee0bd83b682ff3acc28b8eae82f70204313817b008e55c442e8261026256fc08383b12a72196a0bdc17b0102011c6fb853b10ba0afc357800d02fe099a6fbd5b7010105ee04084b70966189c0bd4dbf844236fa0bdc267008e556429d885d02f5273e11089ce82f704c401085dd07621e3410f822702f537cebeb877b045d37c61a1916e8533177414c85de9bd3134c13c82d88a0f141c1d84de181a6137a698c359202d2efe64290ca97732bec5dc8ba329162efa695d08d115a467a570c41f065525b613d877682f705ecac14081a83202023f4c267076d154666d958488cb0d6423240818aa2020457090368103154404093990c46196c31c863b0fd2251c15f88cf911e188c9cc97c48997132c1de488f9a4e1c5419340818d5e15443308623110e196c2fe863b127640dc04082d90aa2188c32d85fd0d5e221c33080810c7624ec9cc826105ca09e426947e98fca1fa423084791a551fa63f295a71a6115ae2b58a6e8aa30e14546932b0d5e06ac2b48f050896349c26b857f19961c8c2a844d79a4e1c6448e432789ae0c9a2a8cd27148e332c0a18551111e22143f488cf266625b4b4c4cdba762336a6efd79b01aa036422c4a8d951a0eda6ebd70d2389336e66d97d70be25b1a56ec1c7076109f60708adc8103171405b81fd058a4b5c13e80809ba30d0c75e4d378afe536a4b9c1a712e506ee0dd8d36846f090411b8e768d4f563c3534191831e06447994dc98a363c5a6e2d18b06aa421a6e1d06306da3fec04547778eee0b8a6dfc2dd139d1ff616887fc9b73096c1278e7c9b6746dc7d480df1e21336668b8cd906222bca499c1fd0b8a539216cc93305b102060de9389010136c68cd8517233d143e2fe93390a1d36be01a803f1c8d36b60d1931a9b5702c40154da986da5652117d4b7263e561206bc4db09b2035c1174d478aa6142a66dd3b12fae26d4b2c82e28d5b07840dbc1db036d05fe1d8836d044a089c20886ad13da1bcca11817e97835bd45d7d087237209547564ba78eee0b9a511d08d238a0954759472f9b4e04dc4d5810b070506ae6a381ab0e5e11ec2438eee8e5f06ac938847d1e2515ae5e08ba70ad62eba383c5c12c3d134e66d978309a51b0e383853e87d70fac3d040d381a6288a229c6c308a510f63c8843c886f1e3c21b445388a61cba60dcc1b23b906ae241847509023bda0d1c1ab034607aa6d3c0111b4d1b363d589c287d70fac3664da5a196445c11d8eee9b4749c428d92a09b4342dc1a191da9b2f53845ee87052a3d36564d583829a37154c68d4d938dc62e326c7cf4101c242f26c6d527180535ae2938d8c928335ac4a04d8d8a2e49e26c5d2810a364aca6c3c5270a2e3bc2658d32125dd0fa61f48cc707ba32c26b5c5210a4e35aa6bac78f1ae925064a08dfe9aff4a7c28d926e9af3145c9354d758f2a1e6c4cb4a03837e4e24ad745b18b62280a6b9c33f1cd535be1ab8fca9adb35b419f8df09adb477c1a190c09ad7145c93a463f8c7e18326b3d0c31f7a06347a04d6185260d541ab8fc29abb4ee4825851b2065355e905851b243d3556336866b2281354e76d80df1f1506ee0dd80e301ca38d269bcf69231603847524b57ad621a424fac0132ce1141628289f51ce1141623084791ce509ae08595fc80ef01dc13585048aef2d5c1ce8b3a8a0b0e842bb41858a0a197422d801903090ab61568d371c8611ec71b4d3788fa121c7ce457780ee28da165c5270eba0b2a03bc263074201dc3da86e51b7610b43549031001629c42bb43a7874e34da6a8c4791bf901de131823900ee1ed437796bb17ed326e00286ee9377276c9b1491f8aaa3722231c463137501de1318076917b118472b40778f6a16f42f181db03b2075c64d84bb00f625242bf9451047210b448f88f70dde5b7498887b907025af4bc786790b2a40c40e0800b00ee22f26a6caf507222dea674cce9148933e63af8761246133a6ad48a8e97fb464c3ae918e97cb19ac2054b0780c22c1a5e5ce8705a23a625b1ce9105a23a7a581c52b1cb90b2e16588a2954b3ca40708fe885b32a9416c8a62960329e452c83fb150d0aae216800d055626da557d4d32b492a868b98ea308f245e252ac03b1ae9290e3368d74933b07944ce49e183b627840dc4a298e9a10324d3c13d167125ce096819f145200aa165d343059525263da966c8f7b2524521433592e60cd23cec79d0c1a1ef44d3494386b239421d5caa128222cec1d58cc4874f0e9c1d28942874f29341d38a54953b4d8428c4a738c4a4eb250ec33b212d27061a7833b1cd526268e68343214d118e23189c11d91252658382f91605095e5f582f917ad092e12582571ced) (ReplayFast.packedGroup 6 0xc441868a5b16d63444109821f11de2dea46dc57f0e322e0a438c87111b62e2c3898b830afe23ac4a48b8691d713a424a8a5a91b7236c5c384e92ec9236e3d983bd1a1521c646d887114b5236e2be842d170e193c5bf83a91b2521c65bf87d783ea01842be87ad07525edc9f043bd8d6600145c48e7f11d62e1c21686bf0d82296c5c08b7915ea01840fa935b0fae1f4c3f18889265221c41de96f311b650e45bd8b850426112c88d94df070a15fc889816291d72e243278e7f000a1acc57a8b7f03ee0ea44754e7f97121e4473f8b810d7e2e1c2748a5b2aa650145c18713171539fe27284e31cfd3a16a098b8093b3030c9ad89d90fa539fe5c3842d14b5387e298955a9bff010c07b4deb802a009c09b42778cda09da6ccc2bf2b6535568b9907d22fe331629388ac993f00e41084bc7800a4caa5d2c3bd29d65912560c00b0afa1f322c3c00b0b0d2a9e8b78ea104aa41ea2c8ccc5192a330c56081331675161e6f58b6a888f1ecc2e186ab12a10e0e6a18e1f1cfd0dd6a6986cb0b210bfea458bf8852b20545534079852a03dc03c975b008602b4adf8261026a0ec41c1878f193d0a5607b80ad015e01e4a028135082a231424a853b250d05f6233928880f301e40be80f7015e0a4e2168623280a23f20bec0f700f20dd4054948d04c208d40ff80fb245644ec1d88295280a02b446281ff01f6032c9159413085a221c50b82ff127612d4223842d015a23146f280a90112072c31284ab096a2f54297865b02fa0a4c6aa85110c562f1c7428d99174a1fb475284e30b0d366621683e7024639ea698d3b32ce90dd607b9405015a506420a407981ee02b403c837492b734c485b43759b32099a03cc267227602bc6ff83b106da0dd4206870d0e9a01e48be895a9bff5e4c6ff4c5d8db631726ffc345015e1052492c925097d30ae615848508d63c0a615d29108da3c825d2cc3d18562e044b78c368e171c2c6ff4b398f5e2ce240fc64f174a207c2444e458afe241247dc8fb0aa1387e23890d6956b387c2378ab494cf1b5418a45578db65e821f3c00b1c8a2dfa1f2ca6707ca0f9a088c55702213a1e3af91c69d0b407c8138fd31ce2406a73dc00b085a5baa027c585009d39c610283649c87002c721467d83da19f43b84237846e5daa735c61b22621462733c78f2d35353e6a796f69cbb1d343b9c7b30ee5378e2898ef085bb0b745cb49df8cda378a1b3c50506ce0d3c4ef834308c2473a1b3c367196d20cea6e883296932d249984a0d941a09b272bc72d23010a560e58b5b139a0a5419195669c8b5cfc5c34e43ae7631026cfcd9f2509390630e933c94531dc451487789c7f119c81a4de38c2e378a6b9c3551ae538c60d5955f13050d061a090b692ef25dc8c64e2d9c5a3b0c23b8ebc9c5b121423c91e893bf277c7644e279cee0d0c75f4aa7954e1c32712d07120c20b448434db9a50a121477c472dac765a143964c2598be0d3cb7743e7984a0f9c5bf469f9b721a7a711c6130c2e43d2710cec506863a0270fceb508e246b270ec34323f11b8e32786e29a87350c243846f1ce516ae0c685aa8d8b39841ac8e7e81cf074407344ff804213fc362401da9be007265ec00b2df9263665e898c99df00146778c129b43087ca6948cf919e3932636cc6d1b41386e0028c1308461e82570cf4706b23cca3f9cae10fe538668b583432115385e00597628c7f19c431f4e1586863aea709c1a102612a4e5498a9b0e262a62704d5f715f12ae61a191cc84973b041a18e7a848b09141258ab89bf70bd4638469f8d3e3c82182c08b060a42826d9c6a90101362e02181369ad7037c7994d499b6638246fd4d158a3646f2614c24f04b6391a5cfc6a902f501f616d807c8d2f35ac6c5427588421a5a121c24304e9141628296a4967b54343e34a5f8f66297a4a9cb3d173d091e3c6824687ff0ffc61449278f52345233dc29712a50b7e33d82de924300cc0178f46841f083c490478b924e1e2a34bc7b10d2d0d9628b8364848f1e5c12342a985521bb24f6c34f23f51406280822713d931a661a965718a131163e395bf258d26763e38bdd258d24be4ce8d48865331145c18c3f185a24bc2d08328925f24bc6344e0f8a62351a5cdcf370a3e3eba4eec9dd03790f961fe8a6707ca2e6a706cda702ea5ea21ffc3f107ca0ffc6534ad9825e04b4015419183222b62704c0e501c63902702c00512c2304a6f4c00505ca304a1c9c7b307250b7e16f82fe9a030cfc83d4229a9fe08a43cd89d28f8f1f1c1a7834b06a23ef23e3c7c706aa0d5c7dd492d9a020d2c1a790bc9247248c39c892c9b0f1a149d482389a0334048554b9d9b0e3c62530cec90a363b421d1cd270746291a4d8c9b106aa0d5c7e34965973a13a44b28a61157a0f845374c21984209722f7c5ef0a85051e26c814709b5348628b852124a9308624084831dd12f1e8118359218526c6810835921812556690932c919f0d64734417f890a05fa385c5290a2e40f22ddc311136115ae39a92aa840f2f1c8db417b82f60eda06bc77b269a035a0bdc69d010212cc25b817b001a189c70283b10e6215ac6f4856b057e233c04086271c0a1abc25b84a902f60a4420883b904ce196c9cc862b0c7613647038cf10e2e308438a870b0b76081c4aa4e07980e421a2b5c8cf1c0a08d43578081096612dc254817b0c4e))) (q (q (ReplayFast.packedGroup 6 0xbbe31d82ee920f15fc24a46c78d8e0b323f2c64329bd1b1e36382c48eb31bc43a7c0170ddd1cc655a94088cef011c29a93cc876b391499c429583de07c40f98a4c85171ecc2e1874f0ea60ed435593e30cee083414587310eea0a542064593930a164c4d289d68b27164c869446b88d6486c2368ed688d711ac2428eca852b1dd41e183b116661b1c136963d00450a2e3d985c30e9e1d4c1da877527c61b1c70d82950b021f941e181350516071c1d88b33184d0a2e33b940b05161dfc3ac42958d8e170c3d9874f0ea60ed470d877527fe075c9f1857f081a0f0c48382950115241e3ba83c31afa1e84355820d138a1b2c38497ad0a5e3c121dac5c30d5619dc10687950f2e1d1c3a6876713660a249c395b90fca1dec00c857f08b21924111822b076a267246dcb9b0a2e14a479a48838a2e396a421cfc90a2e14a47e247539afa1dac3a947e59a124e1cadc875980222f423a9c5c30f6635f421e97b90c7a589c3a689610ea51d3e3c4874e8ea735f4a2a874d2c4e5ee23a7c677145a56cc31381aa8e0b01e41d646c7a6961b1a373cd092cf90a86bae826c83230644150833e8d8f502c07b46adafae099233dc815041d1596019803d1cb1147632789c289b346d48e084851d610f5e16683d70591117636384d90c76191c9b6877b08ba099c18044e182e612e4356445d8d8e136431d936d0ef61174a1788ca88bb1b1c26c863b0c8e099a20fd4d30c8e5462209c5251bed0ca615b88ac860b43a498e8b12852f01bc28c88430cd60adc46d85a11cd5062e167822e814f06fc3a94017802e12e40534017814e0a0400b8539026a17140534017802e1a9435480a709661b94373842d0b7a51440c583290dca005c3739475014e16f435286a9085a0c14549418b8846107c3f2851d052e104c19f818b08f2348c70b8cbd01c61c4c54d418b9ae2062c6ee4329801619eca3a808a82b707840ed81b8814f195c31186e50dce0a04341842d001a178ca5881d703ba11742c080a70aca1aa4270867502b618344cb86ff0e7e1d3c25484b105361c146168b1518860ea41944705826a1662270d4b10dce178c0ec81db03ba0a0422e85810d52195c372842d09ba1384ad1801708b65f2a270c6e50dce178c0ed84dd085a003431181d70cae165c0ec81dd050211742c080a709c2188c33989a30eb25f2c51c8bd08acb1b9c2f181dd08ba195ca5886a90dca1b9c216800d05021604053862313fe104a270c699132d1176216800d0dce178c0ee845d09c2188c3728699002e1cc4a3a83b1258d1386a5886a92b81117637385e303ba52c432b86230dca10b400686710aca1e8430689db08ba1384382834488bb188c216800d0cae1b9c2f181dd0dca1e84140857f296255c427b881508ba5f5448386a9014612f2270c6a90825028e021888309c2069c00680a3008625cc29c81af290a14ec298937527c652c43c6879125de3784782888711fa586a5c5cb8b179d2e9623f8f0c97172ff43b08e8697132e24914851b24212e26293851724191e765d185bb14c51bae28d88ac89c32e1c2108389170e555c2708dd90f3a1e7c3c984231a4a36dc23f88cb0fca12dc375479d970e555c2108389015e347c1098423153e36da270c4e10f261e72270cb870f321e4c211957109c219825c3d56b1b8e347a5c2ccf924061d749034b8382e252f25c0c53b026923f631188fc96ff05dc6cb83d089b7377ca8c42df89b20b7c26d41098212384a5bdc26901712d961a18eb8962700e414e9590931f42cc36990aa91a707bc0f98b128e571e3c1b887f28abf50844694281afb60a044c786570dca12b425982ef13050a06bed898f16ca1b9c3728623085a003400b8699095a1bfc39582810abd2de62368eb096d735d42af498f931e2f6c4c1446988d2120c7544b658dce1e760ee85e4850318ec17782810f392d7e00289e68e6b1cd47da4b298a624e5257ac661275a01da4b5c0470a76529a318c61b001618c44b54acd8582336a32ac519106220042f58654953f318418043d5a65a33fa08ad32d022a0f52081c10306aa2ca24f7d227184915de2bb89ef153d1386210956b09c201da52dc35512b5259e56681be928b17ec2f9890a822304440f549379b62149c68a48eba3063d9c5af917285d7072c17592d891b700e4abb8c9e911700e40198e2e910b55b4a408cac8ea70a6c3a9833e90e34634a3891908e731ce469f47df84da02e2393d4d32dc108de11b91008b0f0c4427487d6899705ec1b443e7800a584410a43bd8426534a1d2c3110dc6257219fcaf517120ef452d83a516f20cfc17c8b7e867f0cfc5c2948b16fd0ef61d28b79067e2e140a183bd085a2e1c5c4864f0f560f9c5c08d1d0896270c1d48b7e87cf5cc4271888b12890e965bf839b067e2e142b983a514b6050c99987df110a377ca8c8b892de62e021d2cb7f03ee0cfc5c2842d170e0f9c5b583a5061a2e3442487e3028615ccac443e796fe0cfc5c28143077a344410f821316f635342b987272a6620d4446968d1d090cfe5c483bd0afa21c446d8cc907ce10b43da8a5b16fe161c17c8b790996035406c833f16f61ccc49b94df043e1e849c78cdb079e31bc5b2433f87521eb42168a5b00c215f40a08ba5067e4262265c42d14b60ef44b382e916f6084c26543e790e215f45c3864f170e1eac1de8b7f07ce) (ReplayFast.packedGroup 6 0x920acc7b315d2342a047c3b1088a2ccc0bf9405001a4f8c2e187b3188a0f6c0ac800b011e09fc4d9830306c21cde111826286c3356c33087030afa474c2bf853b1bbe598213fc771106a1abcb78827e82b3008c080885e811f023c6e388ca811f07a40478a471a4e15f41b0815902461e72364c6c905cd1c4639b871091073e241df816d1761104e9b988831cbd081e2098df70a2e411a0bfc6ab0b861ecc3b8877902fe159c10384c086c74f8c09a42078d56170c3d987710ef205fc2b3874d27c610341b18c4c82ff1aac2e187790f661dc43a693e3081a1894ace83db2bca07b422194050592022425585dd0bc6076c17384dd026a18940bf88cb04ce09b46d48e0082ff04d4312817f04ce09b46d4808a82ff18940bf820717de2fcc5f38bbb14f9081e09a862513ae245439b8bae82ff04d41038e01122e0ed40bf43638c4a567422193e3026a5014b7883b706c6217a2d6c77b08b50d8eb788d5b0e32252a012d34718ae1abc16480252a0a16b41b1895d141e1e6c5404a0f8b861ecc507879b16e1283e188826f175a1cfc3b843638f5e1abca828bdf14ee2db40f88311085621343f883630f362f822d6c6af2a0a1d6c1488a830b5a2c2c09a80611c52398c54e8e4692bb1abc164826f2a0a503c50786af059209bca078839108a54141d097a512ba07cc52c4a0f907221146008b730f5a07cc5688428902f33b43484705902e367448141dd83ba1c12506c1dd2df5278e0ee8b528547077415149cf83ba2daa175c1dd05d501e60ee8078935f0774641437583ba0dd24d6c1dd141918fe0ee863e931707746d643eb83ba0faa4b6c1dd1a35068e0ee81a2923f077448f426b83ba09aa0c2c1dd0309254e0ee8cea928f077450d492983ba32a2087c1dd021d23260ee8b0e918f07744a348a983ba262a450c1dd141d1dae0ee876a8cbb077432e467183ba19c2446c1dd1b81221e0ee8b4681e30774078484783ba57f241ac1dd2f4d01d60ee80748dff077437f47e783ba58a23e4c1dd2c4d1efe0ee950e8f6f077499147a183ba1e820f5c1dd03d51a5e34b8b9d090a11fc6bc8d7e82230774088472d99fa3414661896f176509fe538872d04fe3b5a3cfc1e512511e4e0fa94468f175f244a94787aa6620d444687e7286211cca0047398016423c15a91c889e7004427946b9880a51822a5c3a92f3d13e610f881104f6274a27ac1fd0b824e94a428dab037d13ce010896c85df273c4f342df83fe37b2128c74d0f2e1e340ee812106b209ac726420dadfe39820cbc4d3041a23120a2d5190efe0b7a033c6bf2a320942004c197204e3ef480e8009203619ac72980951fc100260a2901709563cbc7298fbd032e409c00496c11fc1002640387cf032e409c80e88a11fb63ef415b93590012186c01c8df9203603840018d9110064d0440288bb0f921ffc43f8145202e0bbc812862509e6120c033902108da07bc80c863b27421bd427c800f0892129c288852f2046407ca4f899b09ea1eac1a7970489f30bbc8128145202e557cab08549203e13d427c859f094e408a279cfbd049a3f82177c2ef2039090e982880b0485105e14f8dcc85df121472941979ca6065c254901b203a12dc79786271fc21214241846d204a408480c82ef0892003c7de938f049a131c27942ef8afe4e641774145828a40720cbd01d202e051623c8e528203011cadf4029a6f6211c464884d10c61fc442287a903e6105c2e793d30e82065c9fa89ad263200dc219806f269e1bdc08087e111624c2443f849709ea030c014854b028a22a43db86b9135d16d621685b513c6385a073c0610fce1f6c07393328337061c1cd8123033624c239bc4e509d2337a398c31126f5157e01c861b11090f460fa878726650a1e2038e5c841b09e41e881e10abd046639c8737215d033e1108776819310b41488793199a221c00580c91cd2421c242908e81930a443c98ccd0be617ec06680c9050e083400580cf03ca076c0f0878b1a82590c02287310ea2273429d852f056a04641e182ae8f270b4c440879311020b4c06781db142e11b44634793890a2dda2b7c26d04ce0a143864423aab217d4a9d4421886601bc3df42958ade343a0f4c29514a238220eecab303d207742118421170e03ec465442188421e7c3c986f0884310842168ab30f3e1e4c65c8a9f193510865598d1f042607a40ee8421084603ec46583b104c52ace5598d811b9e0d0c6da4a9f9a3e084c2118a9f002e304a589cdb305992ad604484be9567358c1ac8d80952722b428895d0878f3a7c7918f1b078e3c2a51ccaaf2b1d27fe7bd80e1237524368ae9299121a4ab41e392a293bb037c0728fac848310b4585404d809a18d41209574930f002c75248bfa4b61d7c95c44138a52104a45ecc7317da0bd4565460b8c1611e471f460b917a39620e7d3870efe073c4c344318862182a018c5651f8600c473b47a7969a1a243d388be93af39344ee862513ad27764ee89d79fe2275c7db49dd846a4eb47e749d784aa39324e1c74517050a5e30d8296934b18649a744ff802613fa4d1cc6116f91e6e3d981ec8f331ed4988472b8f361caa03ec05300f9091e3cc8246830b17f40c24997846a361a397cdeb0e5d247e48f8a1a83cf079c559498597524b824b9c7591b750e5e0e589dc82b30e5c0ac49618a463722155c6bf0555)) (q (ReplayFast.packedGroup 6 0x25641628db312ae23fc12c89390c460d843548235047e4ea44874259858a255c6d988ff12b209641b0c291115a23821afd7e110ce58b2162c2f712ae149c48882c506be244c1aa88e086bf0afc47242c58a56148c162891300a25b2c41142c584de0f6c16243038b16240217bc2f7096212e425b88e5112e255c488849b0a4e4c2442982fd8dfa238217bc9590016502c16085d30b9e12c43bd8c371a1212e49f6427f8016093410840078c361b6407280e31c7638e433584c90d1e22c445c93091012001c108425185ee252c167820681cf020416640919a761d62014cc7f040e2a8c592802918fa161c635402998fe081c551802918ea13945928c6b0b6a1f5a014cc7f04a209fc63e86bf005231ac1f88c0f01220aec640409186be31aa014cc6b05fa0e1413f8c7d0d7e02440148c80812331fc1038aa303f25e7c42693e317220c0c1038aa3001602440738b2486bf0feca288b90805331ac63e820715465144af785b5172231ec4b785a1012200a2181c2bb181d0bf613f8c7d18d61afc3da830305fa0fd41f98c8127c62e42181c6bf1a690bf61038aa303f231fc1ce979f108a20e41af88f50e3e1e0c3918c59298e1e8463c933119021d343a5831927c6220c631427f84fe31aa16bc64f1d6909fe1038aa309d231fc1ce83a484a315f459240c9819203ea103d34b040d08ae1cd83871661088e03c8262843b0fcc1f8833e840f31fca02871519010806ae28d0283930a4497081450f9505fe30d93f30421030600282e718250096012851102fe1ecc2e180c10892004c9f18135039228a435288350f2e1d343b388470689072601285110b8603043d9817f089200445ea9405001a1abc3b8890b0e8e18ec07f867d098106468248206818303049f180250a2204d40bf9405001a170c3d98d410892004c0c8874d2a421dd43b8869b09520a2c2ee85e30392075c38683b51086236c209870b01c208040028719069e29b4575866f1591080650587f283230094288817f0892004c9f181350b861ecc0c8820110860874206843d108e33d210ec5c327c60094288813502fe112400987b30d5e57944238e0083234f8c3cd8191072508069f185c30f66223416b96bb03231abc206416184461e2a07fc44d174103065748d44811f4b6c1a18200810f22c445c93051012582c89e8e9526ba41a2012c17f280a00349f185c30f6600940438d4108920044009808f0ef21dc4af2890b0e921d34423840d27fe0764a9c822b07ad023e0bf808727c604d40129405001a170c3d986af0d361a9450c828b0bc6075c0ed808f1a5a00343888d610ece231c2069681138a0584ba8408f8b861a9404394050d5e5a9c25493e3026a023c0a387111c0d023e3d985c30bc6076c0ec81d70d4a021ca0286af2d4e05fc1458025001a28642548449001e4f8c09a8d41011e1b242d6408f814e231c2b7961d176d021e0129405001a170c3d98445011e28642ee85e30afe14ec0ec80c1010e52dc3f48380810f1ecc2e185e303b607640eb86af280a003450c86a5096e12a434d817f27c6051c07f8775081a05845db8a4f2b3e0c8c04389d10055058650583eb0c8257ec4e283250de503fe3579405001a286425b817f27c6170c3cb8767136619241138191076e0e8423540c18f66170c2f181db0bba14ec35794050d4a12dc330876b051633bc053408f804a05fca02800d0b861ecc3b8890b0e920c0c31d808f0afe05440f3408fa7c650140068025088a170c9d387b30ee21d343a3817f121657943a4827f044e087404783030c76276c3258385046a1de4206862b0e7e0f6c0f6875b087e143c0b085430ad2094425580a5057a328c6ca82e506320bf4060846d21fe03fa17ecd27148e332c03087232592162436e8abe84a3170c3bc93e30f661dc43a6840d03da0b242608aaf18990876ad788151b29086e06f88f081ff0a441ae84ab014a0af42ee890d194636541729571119200c407f821b0c3608443ff880310164d0410e8cad21f1086e4a690610fda086c86d41618f665014006817f088a170c9d395e50ee21d243a6890b04fe089c181863b13b608d43bc93e3081a0a44315835d02c224fc1b084ab057a1774ab882fd04a239a473c8e65129a39d469386f70e2e1ff217eceb716c60f1a128c2910eb6094417e803d0aca392466e8e4a86c3170c3bc93e30f661dc43a6840d0e920f5c0108815048e37f217ec61b04221ffc401880b26820874349866b1d15058614885c30f6605fca02800d121618ac0f6875b1d123c1c7818eff1ce6081430d84350dee0d943e08efb0cda12ac6268e9b083e5692060c16101820bf4030812306fa24c459c8845028620e41b08aba86fb2b24561864f0d990bf617e8931164629345a086b709d2207a17ec845109620e4460836116422cdc17e8a4a86c305b41df40c181822cfc5b08b351bde24c2060c06102462bbc9648ae301822b1a0b0cbb903d20d8457e8af714822be432786b702c10d860308a6d259214745344303a80a170caf287b302fe003448584450ee24e9c3a4874d04fe089c133427f801a0edc1d0808f0c7a191c11597091196153a047c86d06fa0084423402582b205fc9f194050762023c6a081350892164400880250d5e5a9c42f402582b205fc4cb9405001a4f8c2e187b30ef21dc4485894507b61d3420683d70e6e) (q (ReplayFast.packedGroup 6 0x86e005887283cf002c10d40a7882a029a0c7c00704cd005e00b847d08f63c9200bd285090e3be2003c0070846005c003845e80e3000440b4017883e063c15582b516a2001c3da85e503b2196432b8017085a00343cc86070eb218340f3961100e20b4e00c85028557001c32c818f055650a215ac00712910aae4a48d40831f001c84583591fd906161668113859210140d98dbc810710445568414800f044c00b8185000e0b4c23c8880800f001c00b80830976044c148877f000e044c0058659206e1c9cbe1844d10bd044e3678017030a044c0c7841f1cd2424401a899b26860f1a0c7c113030a020c73e847921c5044e3678235030a11444019341022622b438d86908227005c0c280830cb2195c11a818f0556471c82a8d3b02261bac95a42ab846a33140c24113885a003429887b50225063e11a81850106001c00b89691159061600b8007030a107c8d14185883e020c0038017046a467c8408ea700660614840842d0d9e12641a482b5230a578c56a4185800e020c1f84113821a1542048c03320a1020e0038659002e195c216800d0f6a1e642eb80910eb223dcb6e86bb136e16bca288083031e4e3c22b85530cba0614ad1870902260f14163418f800e1ed40489036810712fc041865d206d001e2648007031e0aac20f8eb28557063c00386590cae0aac9c78457001e15fc22442ab883e46dc23691aa800f1474ab88659002e08d436784b50a6e129c224800f271e0aac003852908de240c070846d1ed914a607280df2d222f947d2446f88de03848d88755210d11be7b787551e75001e23785290cd615540038e2f106239a22aace3d106239da003c0e3000e38aa294ce3b1e12038c75542ab9e4e005c11a86cf055611bc2aa866b0a5239cc4188e388aab107c7554529912638ac3ee8e7685573c9c11a86cf083e0aac8418f6d234a0adc30d87e085570aac23691b0855719ac2368f711062421a0c7c0172ae20aac2b285550992063c294456f90fe0ce2294c50f01ca13c61ac90e6831f1d7400b84f12dba23dc0448555085a00342cd89bb0aca0aac03094b10f762d0c57f8b69169e2cb43d6818f09ca357a278c5550a52005c216800d0b3626ec2b282ab0ade1d74278852f00c22d62278c017055615942b7875d0b3613042648555085a00344dd86cf06b213c41a888e304c21f2c34888b110fe198c2c195a5267e0b2461e8c1709ca38922b7c9dd13fd13c62b2855505560d6427845558aca0aacab885550a5e2f542b74555802e55c436785550a221624255841f1fd63fcc7f3875d0c2e19ac2c285a50d1516262b282ab2ae215be55280e51ad515562cd8659002e2f54224800f002215542fb4565aae2107c46742ab8b36005c216800d0a3a0aac4dd842d083e1d74579857f1596295ca458ae685571ed42cd82ab17aa1964224800f00221d3c2aac0170d7e584426086792cce1602155c59b0cb2005c32b842d001a14bc5ea84490022004c3da855109820aac2c04551923e251c44685970aaa163a28ed571002e107c287cff306b24242278d08901be3d22264c0170f3111363da8091002e11343cc97d72ae240da24ec4f70465126e051849393ea4afa237c00b1a65117e4a48826889b25244138423963e107e69d83f58f6a1d621f8c01709890fae24e9086878f1874ac3405f8b76017a12bc257061637ea1d2d63d28c2232a1c3d2d50fd10df69a1845e80430084191828e86f30dc41bc826282ff00cc0bf403b80761fd20eac03b03a90d8601d87c486bf00ec3fb43038076233217ec74d04d50bde352963c844b08946ca42c5a1620d0c8ea425980161f5211fca9b00c22c720a7ca2b0aa102760868043279a226c0cf81a7013a27340a781ea80a316cc0bc81fd037100ee01d88df04b208fc162883f05ee255c295938300a10bde01d88df096a0962162c51b058908fe12c803b11be08fc162c4b512ad08fe12c823f11a2185c01d88df11c2010422088532612124c257889684b308fc468891104b20b144ab95f5113a215c17e42c58076237c4888259047e23442558899112d096611f88d10eba185c01d88df0a4e1484294895710460144ab889390956225cbf586d512b100ee11f88d104b22444470803b06b2014201dc30310461d741628957007620fc29a82f708462092181c03b107e1484afa889d116a0d5469e834312262394370890085ef00ec41f875d058a255c29a82f7104611bc413893885ef55c449c84731279096611f88d1007620fc18188230a5a238417b895704b2225c2c583431201096630b85d304b20d7a17bc4a705ee225a181c8e106fa02242b48361112e00ec41f835900a20d0c299830286fb129c44b88e105ef174c24b886f0fa200ec41f8039056e0d64abe82f700a100ee01d895706fa225c6ea84a712210df62e9849710d61f0c278825911c100ee01d939685ef061c33b42598c2e0adc6c1423f847e0bdc4ac800b04b10bde17b88de86c3237c4ab88230c3a148c1af423f912e08fc17b88df06c212a44ab436186fa24e41b0895f10b6202447095bd12b10df633a85cf06fa28b42568281002e256448882a30016257c293885310ae21fc44e84f10b4e20fc0c6858d00a214c461f437d8eb60b141b0c4ad12210b162e7895f0a4e596a11fc2f712b208fc14888df0952225c12cc93d00de5f8498e87d4847f) (ReplayFast.packedGroup 6 0x2c2f9812f067e001400a83b1151a089c6098275032e09b45468cbd15820c0400585e5186a08fc3d68f6284eb09d451845f38be617ec09a93e30c0e2a3449a4607832e001c2f285588bf717cc2fbc079032d17ce02180f7032e09b400382631826087c14682130c96002c6ac855d2dca174a2d2c34f196d0b5609a8da705a9155e2ab85a48bd317cc2f48e330bf63b642fb82bd0bff3b1c1aa8e6c8bf7001c3518af48bef3a542f985e91c663b2430c82910d9e373445b8859147e3b2453085270a563b549c180e08be7001c0cb8ea28bd317a435494ba8bd301dc31e8007011217a49db82cc8bd3022415f8ab5057e021434085e915a603f22f4c6c104f20aec20845e58e2a107c2adc00b189e3564619934b2d3d107e20f8196851b002c2ad8a8a81a34d2c0cb8005076233bc10f81c70e66034417287a10cfe0a322e9c00b2d162c622d6c197000a002c6178c4707e60bec1888c11152a17fc68889f1183915763d687ab1861156e60c8311183d15660058c688aa3002c39c91908a673e4485e9251171e450a296c61b0ca911c63c885dc83333ab40cc91b508e2121c8dc45098a7a5562238c47109f105ae312816a88e306647568625236a11c40b591a689f306648cc91b508fa3ab202ac52d2a7617f4b07956100aa262a0ccce0709f255c40cc85310b02154c81b43c18aa6558400d8cc1272106661e09087033214ec60341998782381c9c98539210e0d3c8bc81991b8a042c05082470e5613143db80810ed50f068438c07078213e68dc8ead26de25ac0cc43c1833246ccab891990a3613e428483c1046a102412244f9aae2466428d8509046e55c41e0d199210e22b46e282910e0a0044a5343738c76583a190c62309a10b165a48a21223508c6b88813501c1077e2e094e28313356c2be8702827b04f4769416d8b5a5ee209ec13d245a1a34910846d243205ae31d84d0827b121491040f181e2552a083c35901c103c642f80f100365f1c11a863d020e043e31284d0820f002c07081071cda22b4764410788f20d6485340f181c2041c31280f0820f14440708013089203c6a4e8117011d01ae31e84d08007000c03581d906ee18f40f2810f065e17d42a8406b80060dcc31e808f020e03f4078806b027a474c23890a90ab65f5c11786cb05de011c23e8988827b023c08395812c1e5a82035c0f106e6000c07e808f0c7a0d0c07991cf2c1e474c23e8ab90c4a34a4023806b0aba13e411740f3811e119c2388ab92ae2474a035c0f106e6000c035802301fa023c02b81e503b2077c44389ad01e64e644c940f38686023c08382ef008e262423e846723a615648e740f186e6000c03580230292002c0ec81e501e6001c078821f0279052607e80df04e104f61098a45152e2a2cb358a9881fb2d9473640f19826008a035c373011e041c0354097922a57cc1888a1280d7023c9b392c680070dcc001863d00ae08c41bb808e800718f407883c100ae08c41bb814906ba500c1b981e5027a179483e8e6d05224b1c9b38f3f02d60b9c5cb826f057e011c85a80df005e424c37c92d11b0a1444853842f10a6216c42a80fd10fe1f449a080971b12000c3ea832100d605b416289c30a660414856416d831223b4334816c82d718f43609369132503c61e0863d00ae08c41bb814906e607940ec85d301e204d46c5907d1cda00b402381871e7e2624963800b01be5744162816b078d174e31e805704620ddc1b9808e878318f41e0805704620ddc1b985d3011d0f0631e805704620ddc0a4940306e61444011808f032e17a455c853b0c4a011c1e09745172d17a631080410c7a015c1188377029205441b992c700464d9c5b2827f100e119c42c94b72c5a3e122f2c1970045174e39d8134834306840d481ea81db07e406180ed284d00fe0208dae807b00fc01e969c8b9f17ec2f984d08b7716e43ab94e50c6d16d6aff8135001116ce9b887c88b631f2426845adaf0a19822d3c7ad0f52345a2d2cc5d2389165e7038591a0ae0d6404d458fa94e306a2c6c01b2721162e45390148b13377cac9456586da23ea2aac62304d91546003865a8a6f54643534529a88213a4919451d8ef2065c5c544eba4a61d7492744c98c4a5e449fe865a87831ed414087b882db05b40ea884107810f3e5388ea4872b07844f0430180161f32146c3cf0519038680584c9200e0c0431280e11e5a3504264900706020e54406900f090639421cac4c9200e0c0431280e11e5a12dc80a839509a3196c003865e872b0c040708f2d0992401c315863d072a08147e840e19ca23eec30f8fdf049a002c070802f0992401c13f846d0bd2201c40190090f9e21f441593410952405436c93591b221a3c348831700d6199c0f983fb1186134427544c988f239421cac4b5095640441b2900886033944809848520150bde1a293770b610a8e3308684832f065c216934b1785065eb1e8a152c7a1ed41db82f72c7a1a6400286f125d60c040058cc1275a197c4b982a30f16268c99f86390796076c0f283cf0702178c9ba83950966065c3fc446f86aa340222fc45f069e250a22fce6d06a2391a106cc29041911363af92ac87e3050c0fa806107e1108e00386ec87e313944ec43c58a16446c0e043498216379a16bc6cf046a1984187806305ad0ad665f8ad7062233ca155ca6b15e22b1c52982b115c5))))) (q (q (q (ReplayFast.packedGroup 6 0x31c05d83f91b3624cc5e640bb81da031c2e280ed180202ec330819524a20f445728a84817703b4330819517d630043d783db01ea2fd40cd8c05018e061c0fe8b0d03ee15e421580dd109a2a1443c85c5015a4f6cb0f878d0f2216040f8859d17fe05e4a5793fb25de584c5f8848f022202ec9fc41f19f524aac0f88689177a438a0f8c78525f1066e0ca819a81eb065407a819b804a13e207acbeb01da30040638b0d180a1c1c2b480dd150a260407a419581da300427484e3150a504c5f840ed81da51445ba40ed97d6066c60283fb032a2f340c3842d150a4d1c12b80ec833706545e68187085a2a145f59521268e2f8c12b83e101d906560c38beb00160fdc076c0ed085a2a144a485bd0ad215fc5868195032e4d1c12b419597f6050c2168a4928a22dd454283f112fe2fc41c295ef2faa2ffca5b84a500ee009460240ed96ea2fd42168a85032a166c2d1859f28ae30145ff81d717d61a942a680252cf257bc26283db091e2fc404484e501d906565ba8b0d032a05bc5ff8beb17ee16bc21686a50a9a009426283db0112066a0cacbf516ea2c343da819517fe2fac1ba8c050d4a07b20cacbf516ea2c34092842d150a07c424a8c050d4a00942e18beb034a12ec044848f032a1fac448889510361df45f189a92a422f3224ac75b17ed031e6028beb16ea300424a8b0d018e1304a0c855a89832c341fd84c117e257bc2528bfe8983138c48444a5a6f6213443183fb03e605bc2d093d327ea25bc1ba8683091e02245fa85bd098112566008a851ab613a40cc40c796ea2fac60284a5150a30042aa8bf109c6031c5ff85af092a4d2c5eb449587f6507c17d86830d124dec5e6884d015e21e4b8c84c0818f300435a84e3094a2a141fd816f0b421d043d38bcd18ae02bc5eb941f05f6031c341837511d220cc2478925092915565f584a528262a12252cc0107f60184274873112e221345f887db10c657bc4288bff17ae4fd4247877a87a3193c58b8ce527c6363406e85690af21c1c41940dd81ba356c1cd84e900c226640e883d088835b2c75943d78e2a30021d6c4f7005a19ea1c3c9e916150dd69bd83fb29361732064c0c901ed0c062418eb4851b103c9f1840c84e70e6c1ce8b6882d344848ae8273253105266f18ef2822707e40fa8b3e81cf10ac9f285a6805b0a4400a80470086052407382cd051a5b2c016811302d232ac180838714790c06456828e805b011c00a804301ce05241469357052200b4009800f060208d4130800719ee30241d8850706ba33fc288955f147a1104456891886030edc0a4428d802a011c58f4169846a0eda089c14901ce2a3402182cd008e044a073c0e702930c041468263008605240098011155a0cac604821f02d10c0600a8022851b0c040218149002a011c009800f0cc2330403b8c092f8e4cc41ba4149808e0c04146814886eb557c81b428d8602188c14697a28603011c00a932a8047008c1a78cd0851f4204734847f211d0a36003826c84eb07944f5424980f20eda0b4c60315a5039e0238db2802b011c07382751b66010c073801504ea011c008800f059a1314b6581b305920b341248aad04f205a40d58e3104c233fa0b4c1691c61092639484c508220a3c2db87690eda0dd2073c0e704ea011c021801304920a34660814918110a3614686ed0d5209d2146c249008603dc073804711960a3416aca37069e258a146c0e704ea010c0098609181256bc3118279275226d2124c04301ee039c00a804726620a344658ddf04910a3600a9331008e01dca5b8f05002a4cc40238077296e039c0218011144e052403384a505a909263308d5b2c5e317cb7789e5066e0e7458b8a7901be3b0a0c2d6cb098905263118af481cf09b400382630c7a5ee413a8043002a0044131821f04da001c2e783d72832223a00ac2750086003c07383b104c609b431e800704660a341908015181503ce19d8f3c81cf0eb412482750086039c16480470026003c1c480f3244e08e46ff88cb04f2534c195938f02922a0c53b8a75242a0c6c36a91d681e70e2412482750086039c1648013001e0614be382391bfe232c13c832b01fa052453b8a750636424c07991ce8493039c023800f075a01dc12497c7145d039e1d6800f008e039c03b92272f8e06161c4804718bd039e02382750102003c18080e71196011c13a80810472061466d82e527d625ec62f418581ce232c0238275010209e415f8b3c81cf506413a401584ea011c02180150022003c56c80e70aaa1b1c64592f1270a28340fd81b3030a02044d6838904a22c6c2bc813d0cc2317c22c85531711039e2ae80150022003c56c8275008e010c2d680e70102574426245ad84ea011c021826d04c618f410f97b90309157613a80470086157464592f1270a28340fd81850102190c61289530c46239a2aec0150022003c56c825127c61c6c6714555a7c60054008800f15b21554671871b04a1155602380430aba06cc2aa84c48abb09d40238043059a039c1b1455584ea011c04083638aaa0a82180d7c713dd0a361b1826d04c618f402380430642326213ac19704ea001c2f98dff0ba6192c005812f067e234c08d82ed1ab215741468cef03b617942be85592e0a0c02146c00b032e09d40038dff1ab215742e9864b0762235c14643019bda16b213ac19704da01e40cb826704da) (ReplayFast.packedGroup 6 0x39c657938b0401039e5aa81f7040e0f7ca898839108a5014073412f98420972053c35921c901fe25b8627096655640df401180fe514403f86a900fe1a9400883b700fe001c5e383f4802301fc1db80071a5e25e4216800d0c4e12dc3da83f5075e12843388005096617744fd80a72ba60a2400880190892063c29792cd0e1104462978553043903fe1018209213502761838f4680ff092403f8627096e009425984a9173e132cad9974b2e562cac04e95b70892003c00980f3082a0a6c69840f390ba4dd49fd961502b616043c7850d09ba1f6204ec07f004a2e7c25b809d00fe00945cf8415076e01fc3138025173e56cc35885cf096e08d4462826703760abc29994b70afe308204ec1fd10ba14ec1eb408187b610ac3ba407f87620204097815102c203fc03f88fd013901fe07f80f302c215a40978151076e01fc04083850d061ecc9f186ab0b86072c1c98775026a0fec11395390e9a10ac00483b51c0a284caf985991262106c38886e319c103fe097873301021dac07f87b30ece386c99540ff810203cc0978151082a07f420795232e56590c3b58f0481e7058409783b700fe020400680ff01e63c142a9811102f610542e286972d4e4caa088c12f02c2003404083b701fe03cc0a88111013b4a1c46283ff03fa2b14a91809d09c105ee9f186ab0d364ffc3b3840d0c1a075c192828b07b103fe31188fd03e633dc3d985c301fd03ce2fe822701e5058609794df03e606aa097c07f010216044c6807f16a21604040812f0f12217469882b316b904be1db807f0b020204130824103e61d4c6f4821480ff16f4040800d02c25cac59581f102f659cc4c683b1081e105425e857f165205dc0fe9375025a04bca9f88a10f1a1e446f0897d2b4a01fc4d783d283e302040b08b2b02f600340f8972b0642231494341f18b7a0edc0fe937510ba04bc04e839703e20ec43c78a03044905ee04081612e560c845958bc50afe05ecaf789fc82f72f142bf85bd04e2006ca73416182f60a2c0b0876702f61ecc00683b114321aac9f1840d004a1dac9ff81d70e1a0c9431f8f0482c316fc288817b27c60e4c52f8437087a1d1c01286ab0222114c3a3874d0ce60edc11a81610856111a229c0250b7e4f8c4fa8789014609c2223cc13051241fc8c28985115910c634f8a2288570f943a688c484bb3b84928848704b90f5e2e581b914765d221c3ccf703e6328a141d0630175090e0d7828284830a0447e41c3a05e15da0cfc2c91bd104961eb8c03033a4f8c09a8b0b17e62dcc0928be907360edc070419d833a166c12087b3033e2ac45fc419f833e09041c38b0b27c62dcc05d8be907e6070a0cec5bd033e2a0c6a4819d16e602dc0cb8242833b16f45f480bb0f5a067c5418d49011206745854243833e0e1c759424198061c5405d419f848602ec0cf8bf3120e09020cfc0bb033e4f8c38a8c02833f02eca02819e86d70dac9bd405f80be1e72213d6e90305017e02f8b92879f0054a534067800e4d3403343bd832e0f3a1c8c007076d0dee47b96dd0f750cee36a82df801603420e5c1cb12a108c60d084f6843b115c22c85fd0b1907ce31d832083df18e419041c59b422cca0c1cb190306311c0688c312916313a0c1cb19030607142e0857f2c3d0716620818327c655920c1c1c5030615fc3c041838306307c1c583b10461060e0c1821d1861060e2da873318821ecc19f81ef01a230c4206839b084e1d34337884d0f42312c43c86b3030659e42479405152e57bc61c80c309ca1332068c00503e60cec58c8c3106f6311c3998447043a10c43d987a101a21d34609840d05be16d21bdcc3116320ef4627433b989e30c41bd8c1306760e4462383bd8ba21c542154391989e30c41ce8391027a15fc223823087230dec609833b189e15d42bd8c47120e31021bdc19703e6087c00282e903ca0deca5c879510225314627871518a24f8cacf973883e70ec458c84471862307c1c8823118620e4419f81f3188e15fc09e857d189d07ce61881f3189e0ac4628940518621eb42b98391152e304c24f97410f0e0ef461c4447a7c610c62f28c5088570cfc9f18c5085ff0664164819681db32dc2d296b2811f023c1a780ec848310b412082ff17d10daeb6f93f4848750640cb41dd8cda2d1412188b0834f457c12d824f1d01067e216824117d22dcc62d8c02832b100c1aa82ae819b35ec04ec0cd013a1602066c0cd016e028a066c1af0362067caa0409d816e027405680a2813b06bc0d8819f034e010ca53842b032a02740f58079019a0dac0ee442b8086529c9f180b7035e067c21589c90a0e0ffca2896d1126a2992215c043294e2b720a4c9610291105e16381af05910ff6015822113cd0fee09a89150012087454783fd14c506464a095b703210fe623792d2811b10040464229801e08a2033c00700cd0fc630d8416819f003c06743d1840a10c20cac1d9032903ce30080f287071ebc2d341df83fa077a13fc03304fd0246020809086eb07dc2a5433ba69639ea013c02709fd069601281a485f708d40cb42eb9b861a12138cd370a8d095e152888483e3383440a419b869e2ae20cac1e505d504460e5844681eb15a41c140f38be2114a076c33b06a23ee206ec0e106b242ca063c271069e03ca05dc0ed18022fac05d82fb17ae356c62b81968177066c0768beb180a)) (q (ReplayFast.packedGroup 6 0x437c8738e2321c618bc21a85170eba0d9486d81050b06088c1e682f120e1088e0a295a4820b16a4082414589aa05142028536813b14ec09a80cd002202741a191f6813b27cc04e834323dd027604e834323e5027604e85170dee00e428c82b7100a12641a188bb23ea193ca4f421d904204264f98011035a011c085896b048e4a9c88e90e1253a4aa430982050c5e04242fc813126ce165495281871f4e1d741b28039252a095c8ab83c31471085602680ed12d6082609e834f21c1080e06f819883f72f7407641ad835a07ec10185f901ee0824ab897db02990826ab882988407028407641fb84c606b6ab880470332002c0d690e10c3e2084adf80a1030e4a2cb6c8fa683bb302c20a41ad876e06644f9816b00f2001c00695710c4a209c2e7853d139e0a6447941818c4a5f0a062c235009a2f04539823680b339647e1823b1fad013606281ad009a336c13d8ddf00b2115486581ad177e080c073c02d041d016602680c500b2039cb70866080b30314167804d01ce18ec0d68199046a001c777821d2416004413090cb2676445ca69827f00961ffc405887f042e0d740c0854908b6336cb21801b00b209e40ee855319ee49ac19991e52aba144428f85172056262c93741dd81ce08749058261018a013431d81ad29a6590c1748cdb04f2445c777804b059e08d40cc80112676432c13f87ff1016085c1ae8b992ae632120c0c0c501ce08749058261009a534c0c040c5843a432c073864b009a112c0fd81992416004499d80c5046a001c1308eef222e09fc3ff880b03ba291c693806109124b2443088d52cee1cf439094f884070d6481541dd81ce03140fd8199000e593a062c04d269a36940ee80c50afa02ea062d20b03ba432c0cc801101ce4cec0268eef04fe200c415934d1b4a49cc22581fb0cc21b3c325806109120314543831710ca1d7c3d4976883bb0664026934d1b4a07ec3de40e7835a50bc02681ad0332039c0ee8d690022482c66d82bf246e0d1c86541dd8406039c938819903ba08d47cc82cf219656f4401882b062a037c7774203835a080c15e92372196039c13c9271033201345668d6903ba08d49398611059e3bbc019827f0626200c4158a6700c22cd41f083e315f64f8c5b34203809a336c07341dd84120662073d0cb01ce48dc0ee8347241507760739237219607741a9902a83bb06b410a80e7059a48dc06681ad005a432c19e95bf23c9039e10a81ad01ce0854939804d040607741428bbe83bb06b415e914b24e206640ee9116842b0044101c26d04050826092824f21950136111804d076d080e0fd814c809b085410181ad009a0224073c4bf0592039c0428ad3177d013611a821524e6432c30d819900163bbc01982110ffe202c782925f035a3e6411282bd229601341049116844b432c1aa9236842b004411142038406432c16782150447482c10ec34f2195085611a925f03320044939861b1dde09fc3ff880b05c211cc88b826124e1080e86583b70405082e5838a7883f750640d641cb883e06620d6c1ad0332065c0fd81cb24e506b60d68199032e432c104c26104070d3c90541ad8332065c11a80050016445c10190cb04120b3ca6982e903b6079406a81ad00224cec777804b0066176431a938f24bd06b6865819924160d348158015035a0cdc8f242098332065c10180070446304a101c199032e07ec9398201802209920fdc683033249c4376833a83e3002c60641d5a96e3c120e5c01104d9029e0539042837b04f429280e0835b042c10789e30eed0696066974c831f0d5c1aa8e4682f70044166416f90be028401141618bba177c3c7880e82a33edc4568fe2807b00f47df414d9196066209fc039114904762308a61027a015476540e78e520b22029c05304610126311863d021e047407397d70ef6336c02482bd095e1de2024c13f01ce087c08e8cdb2fae1dec04286cb04c2082c0a6804902a20ff20a6d50529461312073c11d296e04fc130958502c2101c998932d0e66039c67b95af10be007c45485990a8a506448e411d829a0584203813f04c2039c67b811c82c30b3416385cf050e564a0a8cb3301e1053609f89bf043e14141308367069e5384078832a827f039c330411d8a0a0d9c1a783592b5e0382073c0c5000e18f419080e7292633042e7930b2806053400d8439085a003419883b70359039e0038197018a1ec49d686250dde001c1c740c5800e069406287b10dde25cc15d84b7032e40da062c1a50dca579425a839100ed024e66180c51a06047442487e316aa024c56d80e71426058a08ec7ad01ce5cdc5d940e7a7c60802049d419012503161cd8b54812703149f180c503f602b404981790b7206f410382cf1c86060c5aa8cc303ee3414493840f108a4ca44268879109220bc0fd80ad02f216e40de83db1032046c10382cf16aa16ec9f7953f27da0c6466f89f3091e0e6c1ad94732c1251e414e846d08c238da062c09303062d5466181f7040e0b3c5d994051a0a249c422883928b632bc062877f0b5e4fb2062c093040e060c5d994051a0a330c5aa81f7124e211441c945b195e10549fb409381ce501467e8bb302de330c0c183f7040e0b3c7218b5503ee107450f8d050e5a249c1b585a10126213442293d30fe24ca415293b528e60474210813f018a0752073ccfd040e0b3c72181831986) (q (ReplayFast.packedGroup 6 0x19e1018067033205a406b81b5255a3c540e58291049a33120dac067040601040e58199057a05a414886cf036a082474e824d0931082602086cf0cda0b2a0dacf11036a4562101c06703960af40b480d721ce438c838866d01ae439c3678e77006a0b2a033c16900ce5f6a0dac66d0815019e062804d03960af40b481750522035c5ea84ab0a5e00c403387ef21cd019e0e5829101ae1b3c30f96470ffe200c43f934100ce4a649568339254500c606b81cb00e600c4062816905221b3c8208fc3093241120b4c21d0446072c10e8199057a082431081b504fe1ffc4019305268212bc310843f01ae072c21182910d9e019c7058a2102d106d6112821d036a080c72c8f0f008614e4aef8e26844b08740cc82090406035c3678569044a3c5472c8073095e10fc784863112ea3a349c18df2844b087425a847d0099088e25a804c843b082410180d703960a443678185000e00e430f804d018a01cc108904510064d049a784a72075082610180d708463f0c039843f043a082411184bf2b1e0f0c1db80ec8447035c21182fe843b080c7e1807301ae439c0e582bd095e41c421f80d70396108c14886cf043a436a101c0d70396108c14886cf04060af425a84af009a0d6487390db20e2087659382cf1c4a4d34282420381ae13c495e821d009a129c1ac8617257a06140e582910d9e39dc86d82030fc1087610481850236035c0e582910d9e10fc00384bf0a562954521866520e2021456990a081ff03fc2754067a69e0fc48aa40598ade22c2003c175000e019c104821d06b2182c9a68058843b001c10e806701ae1b3c0c280bb04460d6482242238c42327c401934106521c4c348406781e605d421f8067198208740c2803901ae1b3c1aa8343044611f4233822523ee441c60d91ed104208eca9d96cb115a12646bf42258216035c0cc8c09032d088e06b8e271dc256bc1e182fe80cf173c10480d700ce0b4ca01421d81ae240a10ac0d70f71082606b837a83e300442624185830a3d1c1a78f86830b3d1c0f882091f4e10fc0088ae106aa06147c8420983e211f471e41f180fa2b820e4c079033106e606b86ee833b001c9e5417581ae1bb2079c42301af03ccbed828101ae12cc78240f38d521a94079801104da07c2079c011000e065c079957110bd03ce0038197206e035e079800701ad03ce0f986a503e1035e06b80110d59035e0f994f480ff009407980d7088a01fc00884151889035e07984450c4e03cc06b8cf102ea00441504175802219840ba90632fae11ac1d382d715a105d60ce84e309d229ea06bc0f30c4e01fc25b84a9001a1dec263869d002205d46cc82a101ae232c497852920fa45dc7b388e3060a44920bac0110542265c465819d02ea13a41d34175a2e2238c58040f38c4e00441508011132e2fda03fc4a90c4e004407981750966112403f81c9002610149968cb10656587c2c082a1058905d625980f3096e12a4006862700221c1c0fe81df13f6178c0dc81bf0d3a11143c8817507922e9c0e4969510be24bc0ca88ca81e712dc31380f310ba07f44fd83d681e712ccb958b2b0c4e0da4ba584b7095256dc224800f002603ca0f8c0110f6a1aa49ba88c5082a0e8448d41c98022023c31389fb03e212cc0e48011258e0824a1a82bf004609b46bb88ca841300443ef41f182da0726313801103920a044fd808e8393004496381c913e634bc4bc842d001a50bc38482a913290726008808e80f34d2c03c80f6815f10fc03e4079815e002c2168183000a072468e81f109c6065c03c80ed01f2028449641c9839218ec06dc1ff01b5072605781970bee09b20dbd347032d05de13c840502ee517c5bf81b6834f069c72a85251de506b65e985231a95069e2918b0282db00440b6419580221402010c021181105163ae8430825f069ca9841098c9e194405d40f59a8603d4876410596a204f203ec073009a011c03e853b0b1d01f649683b7020a01f41334105820a05ac1aa8402820b3b84926812f02d62b3a07fc761089901f603e83b7125901f603e853d0bbe076429a85dd0f1e158ca5b892d04c2065203ec199079e306a039c04d018a01cc07f810500fa0822082c07d2ae214ec02395b503321bb41368125244a0d3c04d407d808e00444f981050a765b2c09a89fb2b0206bc2f887bf17a25fa40e480f70212051403e4109a7c600441648d30820b01ac07f80112552185c78790e113e64a9c0cc86ed2d7209fc19d8f01100608bc66d882b059e0af4b02831481ff03fc2b4810500d6248a082c06b0492066400886ed151a593a07fc0ff00d6027207fc06b0022092437680ff033101ae312806a81ff2a34693409d84da02ea039c0c5009a02740d68073223e121c746407380e603fc0d6848703321bb41339797024903fe2b481ad00220412039c1ad21ca01cc00880fe80e706b4039819904ce065a039c1ad21ca01cc15e8109068647d2084d0e5255e0a440cc8fab0a32201445d89f32542144c37b810910064d043ff880b02160f3c556853d065615ac1ae829711da4a5c2f595d52b1d04261a1949f23ea4aac29e83ce820b248c13280ba80e7066414881ad21ca0b248ad96371e26012c01985e700e612ac94b40ff869e488a04ec04d018a08544f98011035a011c08480ff043a14ecb658135026e061c06687bf013a426c64390e520c2) (ReplayFast.packedGroup 6 0x3840a08247075a071c12241bb87420edc58b866104163b5a0c2c29304f2049403380af069a1b6c0088d0908fe19340c28d5323f608dc1cd8296830b002c01784a9248e06ec4348184869b353c092425b815e096c03341c9819a0eb20cec2612bca0b920b2c479189104ae10e816f039204ac1a680a907b621ec46c837510921f8c0a081f70f5a26842be97d901b60594325865301ae11cc24281ff0f6a1ba40ce8223287208921a6c16f07b6213c0548375043904ae1c6816e812331540cc403f8256002201ec03f012200f21a3c33d1ff106d6392952b0da206d2181ce111b5106d641b8302832b0aec38a828080eb01d40da400d801a06520a6c0750299082e03a820a848701d41214339801a0e1a0cfc075033d0cde03a849a866701d41de4327801a0ff218cc075084d0c5e03a8558862701d426b430780ea259204bc075012d062603a8188860b00341ca42b580ea0ad217fc0752bc50bee03a83a4855701d4155423f80ea08fa060c07501810bc603a871085c3003427a41e980ea07a216cc0751179017e03a805e85af01d467140a380ea028a169c00d1b290b2e00689ce858b01d41d142bb80ea0c9a069c00d01a50ace03a8cd8855f01d416c42a980ea33a2153c00d10d90a960068a24853b01d448a429b80ea356a14cc07518250a5e03a8702852b01d4b53429380ea232a144c07512390a1e03a85c6850b01d4665428380ea291a140c0751a4d09a603a967284bb01d4a60425980ea33c212bc0750d29092600689aa80570034015424780ea29fa122c07514e9090603a8a58846f01d453c423180ea2a62117c075157908ae006860c844f01d452e422580ea2aaa111c07515ad087603a8a56840f01d456f420580ea2aa20ffc075150d072603a8ab682df01d4579415780ea298a07dc07514d503de03a8a6c81b701d457840cb80ea2932064c075159102b603a8a6e815301d4565409f80ea2bb2006c00d00eb092403a407982de329203ac07500f2191c06d4079813e01d4136806b00f240da04fd41900ea07fc89d922b12a64d340cb83a10a9d01d604f80750a225d6c88d83810b02399a04fc0f72832072404f84b7052609a41c48a34813f01e4a0c81ff085a098c06483890cc2395a03ac0ad00ea09a407b80a9013e0eacaa983890f1e274a03ac239085a01d407b80ad04d20494a0c8b7b019612dc29d80e10b160d644c740cb946e02b621682630cc101d6a0c80750472098c14981ff01922f2203ac157047207fc5bd826900f22f2407b975b01f603240218075019612dc25c80ad09624bdc107851482af098c11c8197179208e458480e1040e10b404986b703fe07240648ea317ce1a0c24281570dbd072e2b68b69052a341a020c605050500d6020875d0a4e00d2057ce6f1dc202bc76d804103963bac1028ee7078e21549a0821b1d4908161028e1503963bac71a821d10b6202428c8ea5059a0bea10ec0af1db63b840e58eeb06b2002471a8475085e24ec772851b1c1e3b8a102c0af1db63b840e58eeb095e3b7c02083590012010c0d88205133e3a92102c5230a363b9497b8ee2839700441a78ec6815f3b8410281cb1dd603dc05741cb840a03dc0e5820986b200220e5c683040a0b340e58047040a38d415b868304120874b83853d1dce1d740dd8a9a843b577c70a4209aae22172102c4b71dd6261c7708ea50db2186c0e584b509563b9c76f934f116e227c1ac80092ae227cc6908ee30b0a5f92101c1750249072e0e5928683cf588405741cb9dc230841ac8343001225ac75d41bf87320e7405d41b5819a124a0b4c0d7262103468e4875d238902261158b3b0716325203fc5110df901be2438066805f00bc860807f1cdd00be0178f41095642ec25a90c3096e431c49580670c4a2f5429790bf09a201ac3158e7120b900be01790c70c4e27ec0b4402fa17a00bc03380890d061b4c1bf82cd20fe05d4068402faae205a4ab880891cde431c01784a71b1e430c0df8d670ef21d7407b8a6e805f431c30b957100121894737802f011242ec0da843300de19ac85f84d100d605ac315905d1d0608143fd41b5a18e42ec3358f41036a125c2638111054e42f20dacf41217601bc43787d104b241fa0b4c0110f8d01fe24190bc80cf019c0ba925102d2497403f928682d305a434181751dd243148c885511a9e060c20582cd0cd612ac9244169a47a3ba2057c0d700fd019e03c9190806b0df445140318a3614ac81e40078062001c0ba80d708465b7447b8245046e1eec31e822d06da306a018c035000e072c06b82cd02d202bc03381cb009a010c0188007052206d445c880908a2438c29c858e836b001c0e5829101ae1b3c4d2869101fe12bc1f7416981ae072c211817500ce02bc026803105224ab48738539115a382c28d83c12545019e05780d7138e02bc0268067095e072c14886cf02d2269445c880908a258ca0b4d29508fa3c22033c0af009a00c4952847d1e2100c6018807d006b001c6b040318062166c00380d703960a4436780ff0a4e22b48738e77006a2d5a018c59b000e035c0e582910d9e00c402080ff0332093478a852716ad00c636780d721ce072c1488007217a1d8c45b88591cee00d41e3400783960a4406b86cf02d2019c0c2800721ce438c73b8921133622dc3e78859078e00c40f38198800f019c00383590061)))) (q (q (ReplayFast.packedGroup 6 0xa44134825716b5035e28780e52346038c8e1957101ad039623c819881c7120c0cc40d7a392032e2428198819311fc03340078f6a05a407981750b9e1ed400380d7042a06e405686bd021e140c3b2903680cb08dc03280ca817f35cc0574087817e03ba03bc0af090611e491c406d87aa4c7a003c14d00f203cc1d0800300da01dc07980ad0d82588c0ba82cf0d9e4eb430780872d42093413f880310560c540728006810f065c0568cdb057a09e4027406d80da110c0ba81d70f6a16c2036c08700da03cc03b81e503ae1eec9a69036810f2f54544406d81e606dc056404f81924b1a01cc0cd102a097201bc61b027d000e76780031d92079c76c813100063b2431280370bfe117c02380fd02160f0cad794e10c0600e49c380852b1e0b7415340398072117c0018ec903ce18941f64039806e17fc17f845e806f00dc76a80031d92079c76c8e951cda13ec30d80391c6601b407084ab1d9a27cc66a804f1da101b608d845e8073000c76481e71db239b474a80371daa00e4070818d19aa05b201cce6d0072000c76481e71db2186c27d8e950cda17fc1ed80371daa021c3259571027a33542908d3d00da39ac45888b701c60d0c982889f13e605ac9bf97e51da23b2c7c486f707a2097c41e40879cda000c76481e709f63b6474a866d1dae1b4c31988311162021c11a84ef260a0b3c4f9934d26fe3b4476583b9086a18b4ac686f5063e56bc75c41319dae0476369805584da1a141014037806e000c76480470a7a529c07e403780aa03840018ec903ce3b6430b8e33006e129c7668ea311c6002c36c87e080ab000c25a8ec88007000c76c80550b86036202ac0550006036476c40559daa149c3ad93e300aa38cc4af8857113a16ac0708e6d06863ae40858131002a3a8a02ac0031db203040018ed901ae3a8c02a8623023a4ec415080ac823b0b0411181ee800710fc123811d1daa1a0c736899100060912123ce6d048e0d54057424784b639b408e8ed505fe00d474a411d84b604747368355015e028407e411d823a10fc123411d9d9e10fc12d84770a46047476b425b81c20d6473642458a4e0912123c6831d9239b44c88003048b08e445640559dae11dc76740039c661a0c736899100aa3a8c0568197059a0b2416d8a371cda000c1ac80e1034217a433040559d9208d428c88ad100e216451b8a61264a257c29180e11daa04f402a854084830afc9d880c08453533c672422381ae0a2a10cc0cd257d07ce06b876a8033006411440cf8036033a0f7c0d71a31079606b88f683b3035cb95401f803e02b20ebc0d72db907163258596838715d4b82418984b6207207ec9c101f905b614f855e82c3004435c414d872205d2076c04d1b46146c5d240d9829a058406080d701b206640e282c481b3058406b80d9032a066206cc0ed02c20304080801101b21b2ca6994b50ef6546417384db0952275415f857f1aae0fa48ff414d82da0304080814d29a65464a5b857f17ed053606b8161029905b606b8011046a0a8a076c0d711fa0584080801101f203b44b582d482c3079c06080d702c2188c47e8339095a06220b0c0d702c25944274828682c3079c0b640c181ae058412c80c103861c5409d80da8387035c27484e50e2a33ca0b7c13b01b61394679413b89d2138c11140c182c24f8c0f381010b861abc9ff81d701820cdc09a88150a6204ea060d3ff03b6004435780d7011e1f1c0b780c110bd06f600892c682df1dbc1e180250dcd05860b786270c4617d42f8816100223c14321843a82df058408080d7002203e44b5816f05420e820c8c7c7087a0bf43ba41898522040406b80110542265c1d081411aa905be008816d03e65b9a0b6c011146d058600880ec82030404082c0d702d90406008810101ae09b434280bb024a0464084834f0d0d04060808105065e17f406b8011064205841329063071202ec09e81890c0905860808105065e17f400883210bea0cac06b82a10fbe281c116945f02c1041606b801106c605bc08081c102160e242b08011037a21dc082416f8216004c08081c109da06ac008816f03e6118a0b7c10107120044131416181ae004413683ad074204f40c4885e8203058442e816f0b7a04040d5801103ce14d407c41018a7e04042a1416f90ba00440b781c3002206443f288b314224c7ca2483250a190646008850b032204120e1c0110bba08642de816f8b5e12cc09a8905205e4c7c08241618642173c008863d03de0e040ec816f01ae33dc0f2892903e6007449981610b7a12cc1e28b51026a070c09e41058aee04120b7c0d70bc228b2006c0111e0a00341324159869e0d447df400d801a561209bc02d026d00be01790b681ef34e40734091a0ae02447f840c98f8e2cf400a8229041d02b614994510526056412080ad05ea0c2c6388241015a0c2c38a82d8815b02b410280c90e2a0892064c159052502b614980c9015a056410e40ad8526090406480f7015a0e7c09180650ca615f41db80e11dae04f45c085e881ef05640b740c984820bcc38a80c8815b0a4c0ac80ad0e2a03da120c0bb0526056438a8bed17b20be40ff41178d42045c3bb4145828a04ba0ddc1bb0249061612d8184838f042c1ec4031806201320ddc24106222dba0a0c2970ad20494149819701760edc1d087ab03760c4438a82d727c6090409196250ba2) (ReplayFast.packedGroup 6 0x1e44a7f82e505d209d40738173057a056a01dd3e3039e07a41218169168602a44998167197e04cc64e821f0076070c246806d199d00ee9f18243039e07a40998c9d043e13cc05b85c503fa00ec0bc8051005a092470f81eb25de0c143ca872e8077059c9f18243026632742b480a902d232fc27386b5126603bc20c8a0514122d0c005818719a605c401d8143199e04fc4fb403b80c2030c0fa94cd00760d841af84910fc61f4c43d84cf089e057c074811f0133049c04c4133a7c602a40b48b430266070a0b3d3e3048624cc07784190b8a2d0c0b481cf03d23684a6993752bde3274109961f0f46334c2b481c30e8a06d4477413f870a4f8c0e781e903860ec438c8da1043e331c65f85c127c62d0c05481f5039e090c05b830505d2018436b879102ce333a079c011005a105c163813f082206e4079413f80220edc2e4819c81e70b9417187770f2e07840e34037802209b4079819700670664128932b03ce04fc0658259006600dc1ac8e4c84b30944995813f0196066424281e7006600dc48b413f8332094409f830109b109460cc8251000203940b58c2308da233a128c199163e05ac12842578c4a088a128c46916f246a2084c1090249001e0038318830b001c0c24141800e05020cac0070329024e0038092824b001c092419f800e067a123c00705410916003833a8307001c0c14229800e08a2089c0070225090e00383168473001c1c1422f800e1322111c0072f45086e00382b4842b001c17d4203800e0aaa0f7c00705e107a600382d683cb001c69641d7800e33da0e9c007162d073e00382ba8387001c15941bd800e0a620ddc007052d06e600396d0836f001c14a41b1800e0a220d1c0070501064e00382588323001c65d418d800e2d2a0bfc00719cd05f60038c8c82eb001c5d5416f800e2d9a0b4c00719ad05960038d1282af001c65040e3800e323a065c0d1023a032c84780e3122d032e068811d019639a407188ce81a3047400884ab096a06640688157004a0532068c0d701a2120441d41578bbe076c23884dc829b001c0b7411d823a05341a79180829b001c342826d024a06640f386d301ad04fe24284811d6104760cc908f03ce047406b409d8d0a0272098c37f059a04c419f8401027e040c09a80ff118904fe003831708561dca09dc6fb064d04c616693e3158a0ffa07fc00701fe4f8c2e487b3004a28a408080c10ece1aac2bf85b109b60a64995412f947a386423e812081ff5c1c00881bd0f6616fc0c840e595aa039446740fb81f60b0c15e800705220edc07f89970d0a012411c40ff800e0e841db80030eb603fc05681412d7a0b9c0ed8cfa81ff035c892907d0cda05fa07dc6af2e0d03be0038ca7045e0c4465940ed800e0a6c38c82508147028c00380ed17460c2c07d40ed861e0c340ab40a3800e06ea04bc0070625017e0038096807f001c157803f00bd0216188820680f3001c2f2831680eb028c29d800d902a0054056803500020032021c011006b000401a807512c500d61488079000200d40218055069e4892021c07d087e00d400096f50086033497b80ed115901e601a800100f2121423b86db00aa03340e48b811ba101e6000803500ea367c36c8055039201e42cd81b12d960bda03cc00100ea0a4403c812f257233146dc4079800201d401a86d900aa07241a18e2c80eb02dc5c040358002066406b932b096a00cc071868504da015427486d3004a03440ff4033a11e12147344001aae20004019807907d500ce08280012ae200dc1f54001820a55c403a800101de1312000d571020a036c11a8075010a0af407f8001035e04d427b857f2abd00060058505006a04c466289cb0db2086c24c88b100024d14019834f260a09dcb158dd100060ee41dd8bca826304c423c84611e0500d68a8804d1c1600d40be8f1081ff5b2c042cddb010a036e0038660810b01d405b8007020a1de404282bb00ea00540f480db2da2311206dc0070506192c08d8263070a072414087a50386074c1424085800e04143bc8075058e55c413c808504c6534c06681c901fe0ad460d80070276139406d40ff800e1de407f830702ca02ba042c007058e09e469c96d1009d01d6003800b020a065c16f80850146090c03a833704c64f8c0d88317053203fc5c2821f09d20aa2042c1052ae21314b6580072ae212fc0028197002a0a6409f810b174e0214193413f800e55c426284bf002a04fc0cf96d1258d04fe29c81cf0c760dccbf481a30bae1f9a098cef508da4992079c6af01b1008e071802280f301e4071c01101ae00dc0668b81019a4ddc19b81c9147a130c1fc82ff068600d4891403781ae038c1a78355006e38bc0c98f671ed225acb658f6b1eee149c01a88ad1eaa08ec1a48f50806f0d0c01b80f312d645bc065812081e700dc1a1834f2b1603cc11a906308122a9a079c0e3006e222c06b851910064d0440288bb100e21641aa861b165e2374b658dd70eba266c1e388ed234228f42f6864f1c1e24dc38e4037aae2038c1aa80d70c3606640798519006e201c3e7813104fa364423c9129030e28f48c29197075a37d2098c519100e216475380af12be1102079d57106aa0d3c5509571098a14e4b65959907f213f445540e381ae0adc1a7819301c654a2077d6cb0599035e06b8eb681c7038c1bf829118a60a32071c0cd0086)) (q (ReplayFast.packedGroup 6 0x1be00682250e2a0812036c3f300d60e6c0348b8d109a1fc4006806d040a32440468c892bde25c463b406d801a01ac091839b00d22e3442487e30e2a058c112406180c2061c034831103f2015c3a183e30156212442688450fc61f6c41c879301d6021c0e681d1017a0efc1cd831d01320572034c069001a038a035c00d2e362cb2034c71502f90196632800d0e2a319a031ccb500bf00043e3405d9f963f6411d8e6080b304f400080e080a3105c05c401d81ca004e01986250446173c0eb816b00a201643128011003a054c198832d265a004c2248543096a17242e582cd03ba008200ec01102d6014402c815300a2016400e8aad17aa12d425585ee80a3095c019800700b2189400882c9059a05ac08781d7001a01742d883cb0b660144208405d802217542ed975512ce020a019c00d00f200ca02cc06b00b205ac3128d290a1255c408785cf059600340ec807901ae015c2b88eb1107608fa02cc25703ae00d4312810f0c7200442848047076223e41694035802256bc0e48aac805f0d2c057847d069e00ba000c0010066014c03c400180b200d4000826c806b017c1d88011006a5b2c02e84c480bf00cc29d9571151a025a02ec0590066033417f813500ea03ccb994035802200d41664059876e036c01986850281015600680d8809301bc057403180620372021c3551add00ae0de80d6801f00340078411082a0f0c05a80a501424b541d8836f064600ac3bb81950086177c0ed80e501a205ac02e400f816e02cc02b8183001e07f41ed800d0762103c4d7832301a61c5461d823112e230ca021c00701c900de1db80db04524602001c003006e018c0324003876e0e840014037846e049427481d301b6082c7894031869e010a014c9890336287200bc0171401009638a870f293d008e0f18030801b1ecc9f180250b861e249ff81db00aa00dc25d84c500f600a42bf87712bca28a433e874d0ace03ec26f93b1296e00342a2805900365584133400d898a09ac27b800d0046557c1474029804a170c01b805527fe076c3d993e300be01c4bc384c5097601ec3b895e5145219f43a3856705ce01a411581b1005218a4024806d04c6036a038d3e3026a00942e18037098a12ec03d93ff03b61e243d995e503da19f42cc896d09bd01b606b8093052204d43ad8385076e08d40a8829d2be60d64a8089df2101017e2c08788806f015435781f3006d01569ff81db0f12170c01287b327c6017c2bf806d01821abc02a80710e9a1dd2038c3e500ae0ccc0ea820080db170c3bc405f8b861ecc9f1813500be00243bc86af0101017e9f1805f006501662df87b30f365af42a286ff04e1015631181e480870d447e5403f880e065200fc3592065002e9128054800f001c0cc8007096a12dc005801f007e14ec29780a7038a57c421f80c5095612dc021903b1f86411481e875d09321614038404389560d6498390db21be01644cd403f803e001c25b843f00fa164421f800700fa12ac25a80930e162554850401f8c4a036c123801f0c4a55c4003818103ae358415e89b5004a065200fc02500f1001e02b84ab003e00fc0de877b000d00fe04880ca803f024406580b7003e0094255808f007e07bc09a8091008612d425b8085090a01b4088841280db024425a84b700d900fe05b8025008612ac25b877b036200d401f401f896a00940488043095612dc2bf80cb011e027c0a3877b08ba007cb8b409f8326021436d820309ca06340bf8191056205d2048c043095612d425b87790121010e2558043004a024611781930e2a0532047c14d0ef6073a021c043004a065406540438086099c25b84b5095600943bd97d700da0532021c4b7096a12ac04782bd016e032c0128091008607a42c881450249024602b826d00aa02b40f480a30aae1b6c36c82cf0b424a6c4169160811f023c02b84ab045e001a047c0cb00ae060c25b809b04d20d640484085917e1d84033406d8ea21d746154057801600ca029d3e301fe04d201dc10500d6173c0eb82610076087c0de8021266252dc1b3402180420b2201dc00b020a075c130803b065a027c5569692807709840eb863d133a023c063803b0466015c029403b820a01ac72081d7043e0b3c13082350076000c06f8b0500da0c5436c8084813f0cbc5ee80f0810b07ec07c406d800620a4400827f2d6900ee10f8b32801f00cc9f1824303d2073c01d806d0ad202a40fb80850b8215fc0e182390752003c1ed84052f3e03bc4248845111220e404f80b7060a02c40d0811b134d02c60e185c1039e07a412181fd00a2077c15282ef019e1b2c137821b281e5bcc686409f80764f8c05481f7010a070c1d4824303d2073c00783db2f3e211441c840501de036401680b105920144137940f02ca0c4404f400f8b8207f4a4293d705de003c01682e0815305bc188821c810b4f8c0e1803b0e320214049406d80764f8c121806d018602a420280ef07b609cc0e183b1047204ac09e80e10622044c0b781570852055418d8a908153073c0f4824303fa03a405485c110260b84a428791001e0bba074c1cf0486002421283dd01c2058407740c380da00ec9f181cf03d2090c01685c52a6e09cc1d8878f0f2204f4177812d021a052c0e5406da7c6073c0f48243043e171403640a981520c4410e8129040d02a60b78129012501b627995370f1e) (q (ReplayFast.packedGroup 6 0x336c03040479b960182022d4d300c1010e16781b080830b3cac9403d859e068a01cc00312c500ae00196328053000c04d40258006141200fc003211d006600190a6802f000c84040158006422a005c0031cd1002613c8060800b000c4a7818f0086121c4d8400380120014001800b049a093c06d8874801700540018009024209540058013147a000401540158012000c045824d1bf9002601b8005800a09b40098003069e0d6407e802908fa0162002c003000a002400a801318da02fc1a28001003d00561aa80668013015c11a80090032000400a8017000637444568511295a052200bc0190002000c00b847d08f2208200bc015003200240028011007a09840018001147a0bfc00b40158022002400c800100060054710802508f2000c710847d104100960018c92802b006411a8009000200e400a8003004a374425183290a22556c0a44025846a015c0048019000201045498003004a325a020c00903e100f6001834323d100e6001812e805711f470c40198012000c1ac97231bfa11e47fe4009800a000c21f80130012000443a8019004b120c039401980063872005c0031be100260028013000627e2002c003000a00640128003001211fc00540258002008e63680bf003f11f46b64019800a192c0018019000e0d540248d6c80330014008800302f60fe41aa82450686478a002c0030032007c0028dd108f6092a002c64b090e001200fc019000610fc00f8073090a1204125400d80220b2416d8dbf0f7e00340ee401f8032185400880030572122c6fe808b0e6a09fa00cc0190c9600040018308803300040088235000e015c79395bb10064d0400183590572022c36a83431e5614b438a86908017000c0578353067a393a002c0030496479c23f8e1c8007001400c84b70046004c06581970006009410a82c7007a033400684d30309000e0118003000a004c00c80cb037e12dc00580130196065c15e80ad000e011408b80b7096a0eb42a180ec8033008c00c805500ae00140098039059a04c402394a7031214f428e401980460014009801f023a065c056824105922ab413d806b29c20064073401f80460014009801f076500960028007000a004c1aa80491361008e00280132f2609b2007c32b2b560cb2002c005001e008c01280410096065c015404186aa040c12680ae804b00dc011c025000a008c00782610082042c025802b002a2d7a025c10b034a2c4a020c35504110096007802506aa0622012c025006d00e61aa81030312019c6f286d50249009600280110046003cb9982670442009400080f729c200e437d8131041e005443840058046003c02f8101000a02e469c82c704f2013c6524005801e017c080802304c6088410f87c7194a2cf408580f7002a001409d403d806e0d541294023804602b4007802b820600041aa8976804700ac28880230022003c01e810b00020f3c10c813112ed00f6288809701c900ae011802b02160044007803d034a04c201ec057046a22b4007802b000201dc026402b846a003c02b88ad14b500961aa895b019202ba011c023001e017c0809503037a3292011c00f004602b46524023801e08d402b87c7004632940858451002a201c09c885900fd008e1aa89ec801f00941d8802b001e0094a7083c3038200040808023030e06bc0d981770a7e25040db808911d500ae01283b1001e0094b4a8bdd000200f44d681a9005500f62fe822d015a3304020402b801e00945ee85fd093a098a012c02500560db401b80db20c500ae012800f000202e41d6800f000202e401694a7020206cc0348050804b003c000802327c606cc0128da1043e098c1b7804b0342568406a83e705c900960078023035e35940d993e3030e08d402b8001020200f47208211100a22ec025802b037a56845da8d2b115a0094894816d1ed5012e000810b006a1b0c09b403d801e008c0d4837900020404131956306ee00f400781b3035e4f8c0c3805700020404ad081bd05da2ed4475403d81ce278c20b4023801e000408080a1075a014c041401f86da019200bc04d09062c42007c01700d6007c02b800d001e16f4698401f81ca007c11a824d049e036c362401f80d6039400b88af057a015c00f88ad0a22025c08b8cdb0045007e02b803d00d6004472082110ffe202c072806d003e01340dc806f00960ec41ae821729f20b442f58095229d005e038806b0022017400b80e501b608d41308057033e1b8481788ac80bb005c035802181ca075c2e781b901b600440cf83c3051a0cb419880211b42006c9c781150b0200340ef8c0a802f01c4035801100ba039400b82ad06b2083419481a708fe06b202ec05700e201ac96a846500ea11fc03c88ad06b2017203cc5111a8e357203ac6c500ea22b411e83591c9101d62888d47292901c60358ad500223904036827f0ffe202c126801f0372173c0eb806f0096067c1e1828d065a0d7401082cf042d007e036801f090a0132037c3591fa901b61ac8e5480d70d3c08340698dc214fa004c00906a60d02004c347001101968318037801a02ec01b871503fd00de05d80370006161c092403783760e8401b406180c231c4030800d24c50186030800d03290186035806900da0184113858717290186006806b00d2015c0378071182a26e44de8c91126613a4030806480e301bc035858700d1) (ReplayFast.packedGroup 4 0x33000e004400280db001200040d5800313e619148318125021200a400f4009800e001406d8051006d001e00280db000e0004026809c800f001406d8685021200c2002c007000a0004004801303ae002c01a80228017018c01783348013001c02a82cd000a00041338003035627cc0074007800e001400080030026260a003c009000e0014005803b04c206bc17f83ad029d002e0028001005a09b40d589f30316012415e800c80130014000802b04cd001e0028001002a001c00b80130015001e0028001002a11d40cc4005800e00ac0024007800a004c02a800704c20074012800900320084163801b00ae00f402787190ef21724021401b8c76173c0eb932d06620cb4020858900360dc4022879f008d008602a80130012006401282bd009200fc99680531ba6013a00cc01300420b32004d7231aa24282003c005002603e422f847902b20062002c26d00720024003800504cd003e2558df2800b012c51985650009002601c826d04ce012c70094b700b6016402a82c906da2ab4004832d001e1c04013400b803e121c005402b802600aa02cc0011c06099a028c2eb07650026195805100110036006806080af5184030403f859e00fa001c00301e9014e167809680a30b3c181404f859e0652026c0030231012e00185928093)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33386 : (runProg 6 (evenMask 217) (s33386,get4 s33386 0) p33386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h58 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33386 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7104,(R u1 Z4 1)⟩,⟨Z811,(R (R Z4546 u96 96) u124 124),Z7638,Z811⟩,⟨(R u26 Z1519 26),(R Z5310 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),(R Z6603 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R (R Z7205 u82 82) u88 88),(R u65 Z237 65)⟩,⟨Z1063,Z4779,Z7763,Z1063⟩,⟨(R u36 Z1835 36),Z5493,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2745 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3955,(R (R Z7313 u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1194,(R Z4921 u76 76),Z1194,Z1194⟩,⟨Z2115,Z5846,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z6851 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4246 u124 124),(R Z7509 u88 88),(R u79 Z659 79)⟩,⟨Z1392,Z5080,Z1392,Z1392⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6178 u82 82) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3235 63),Z6971,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z7123,(R u65 Z28 65)⟩,⟨Z949,Z4662,(R Z7668 u104 104),Z949⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5350 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6679,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z281,Z3756,(R Z7224 u82 82),Z281⟩,⟨Z1084,Z4805,(R Z7820 u104 104),Z1084⟩,⟨(R u102 Z1901 102),Z5651,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R (R Z6793 u68 68) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u26 Z465 26),Z4026,(R Z7381 u104 104),(R u26 Z465 26)⟩,⟨Z1261,(R Z4954 u76 76),Z1261,Z1261⟩,⟨(R u58 Z2148 58),(R (R Z5963 u68 68) u82 82),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u63 Z3023 63),(R Z6878 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z703,Z4312,(R Z7528 u88 88),Z703⟩,⟨(R u26 Z1409 26),(R Z5141 u96 96),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2358,(R Z6223 u82 82),Z2358,Z2358⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7006,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7154 u104 104),(R u1 Z45 1)⟩,⟨Z976,(R Z4733 u76 76),(R Z7698 u104 104),Z976⟩,⟨(R Z1737 u38 38),Z5400,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6727 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7243 u82 82),(R u15 Z308 15)⟩,⟨Z1112,(R Z4852 u96 96),Z1112,Z1112⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5733 u96 96),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6813 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4080 u76 76) u96 96),Z7436,(R u15 Z518 15)⟩,⟨(R u26 Z1296 26),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2184,(R Z6023 u68 68),Z2184,Z2184⟩,⟨(R u63 Z3127 63),(R Z6906 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,Z4366,(R Z7558 u88 88),Z723⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨(R u112 Z2387 112),(R Z6387 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R Z7044 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3656,(R (R Z7181 u82 82) u104 104),(R u36 Z159 36)⟩,⟨Z1005,Z4756,Z7735,Z1005⟩,⟨(R u36 Z1819 36),Z5442,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6745 u68 68),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z366,Z3874,(R (R Z7273 u82 82) u104 104),Z366⟩,⟨Z1174,Z4889,Z1174,Z1174⟩,⟨(R Z2029 u111 111),(R Z5821 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2883,(R (R Z6832 u68 68) u104 104),Z2883,Z2883⟩⟩,⟨⟨Z588,(R Z4148 u96 96),Z7486,Z588⟩,⟨Z1355,(R Z5048 u76 76),Z1355,Z1355⟩,⟨(R Z2237 u111 111),Z6110,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u58 Z3196 58),Z6941,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z748 79),Z4494,Z7584,(R u79 Z748 79)⟩,⟨Z1503,Z5253,Z1503,Z1503⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6523,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3433,(R Z7084 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7110,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4551 u96 96),Z7643,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1536,Z5315,Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6631 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3719,(R (R Z7209 u82 82) u88 88),Z247⟩,⟨Z1071,Z4784,(R Z7778 u104 104),Z1071⟩,⟨(R u36 Z1839 36),(R Z5501 u124 124),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2768,(R Z6770 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),Z3982,Z7332,(R u65 Z437 65)⟩,⟨Z1198,(R Z4930 u76 76),Z1198,Z1198⟩,⟨Z2131,Z5854,Z2131,Z2131⟩,⟨(R Z2961 u122 122),(R (R Z6856 u68 68) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z686,Z4266,(R Z7514 u88 88),Z686⟩,⟨(R u26 Z1396 26),(R Z5086 u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2319,(R Z6190 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6977,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z7128,(R u65 Z32 65)⟩,⟨Z960,Z4682,Z7674,Z960⟩,⟨Z1629,Z5362,Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6713 u68 68),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R u102 Z286 102),Z3771,(R Z7229 u82 82),(R u102 Z286 102)⟩,⟨Z1088,(R Z4811 u124 124),(R Z7825 u104 104),Z1088⟩,⟨(R u102 Z1956 102),Z5680,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),(R (R Z6797 u68 68) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u26 Z475 26),Z4040,(R Z7401 u88 88),(R u26 Z475 26)⟩,⟨Z1280,(R Z4963 u76 76),Z1280,Z1280⟩,⟨(R u58 Z2155 58),(R Z5991 u68 68),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3042,(R Z6887 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z709,(R Z4328 u96 96),(R Z7534 u88 88),Z709⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨(R Z2373 u38 38),Z6255,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3268 63),(R Z7018 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3616,Z7159,(R (R Z87 u68 68) u82 82)⟩,⟨Z980,(R Z4738 u76 76),Z7709,Z980⟩,⟨(R Z1762 u100 100),(R Z5406 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,(R Z6732 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R Z7248 u82 82),(R u79 Z328 79)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4857 u96 96) u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z1978,(R Z5738 u96 96),Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R Z6819 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),Z7442,(R u79 Z550 79)⟩,⟨(R u26 Z1300 26),(R Z5031 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6911 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4428 u96 96),(R Z7564 u88 88),(R u15 Z730 15)⟩,⟨Z1481,Z5201,Z1481,Z1481⟩,⟨(R u102 Z2391 102),Z6410,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3357,(R Z7049 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z194,Z3665,(R Z7190 u82 82),Z194⟩,⟨(R (R Z1020 u68 68) u82 82),Z4762,Z7739,(R (R Z1020 u68 68) u82 82)⟩,⟨(R u36 Z1823 36),(R Z5456 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2705 49),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z375,Z3879,(R Z7279 u82 82),Z375⟩,⟨(R Z1180 u88 88),Z4895,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2049 36),(R Z5826 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2906 u104 104),(R Z6836 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z618,Z4166,(R (R Z7494 u88 88) u104 104),Z618⟩,⟨Z1364,(R (R Z5056 u76 76) u124 124),Z1364,Z1364⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨Z3213,(R Z6948 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),Z4512,Z7594,(R u79 Z754 79)⟩,⟨(R u26 Z1507 26),(R Z5265 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),(R Z6543 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,(R (R Z7088 u88 88) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,Z7114,(R u65 Z20 65)⟩,⟨Z887,Z4630,Z7648,Z887⟩,⟨(R (R Z1549 u90 90) u96 96),Z5321,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6642 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z261,Z3733,(R (R Z7213 u82 82) u88 88),Z261⟩,⟨Z1076,Z4791,Z7791,Z1076⟩,⟨Z1886,(R Z5508 u124 124),Z1886,Z1886⟩,⟨(R Z2777 u38 38),(R Z6777 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3992,Z7340,(R u65 Z447 65)⟩,⟨Z1202,(R Z4939 u76 76),Z1202,Z1202⟩,⟨Z2136,(R Z5866 u124 124),Z2136,Z2136⟩,⟨(R u58 Z2976 58),(R (R Z6865 u68 68) u104 104),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z691,Z4286,(R Z7519 u88 88),Z691⟩,⟨Z1400,Z5095,Z1400,Z1400⟩,⟨(R Z2342 u111 111),(R Z6202 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3250 127),(R Z6985 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7133,(R u1 Z37 1)⟩,⟨Z967,Z4698,Z7683,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5370 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6718 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z290,Z3810,(R Z7234 u82 82),Z290⟩,⟨Z1092,Z4832,Z7833,Z1092⟩,⟨(R u102 Z1960 102),Z5692,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2801,(R (R Z6801 u68 68) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4048,(R Z7408 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1286 u90 90),(R Z4984 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2166,(R (R Z6002 u68 68) u104 104),Z2166,Z2166⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z715,Z4348,(R (R Z7539 u88 88) u104 104),Z715⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z5173,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u112 Z2377 112),(R Z6323 u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3292 127),Z7028,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7165,(R u1 Z104 1)⟩,⟨Z984,(R Z4745 u76 76),(R Z7715 u104 104),Z984⟩,⟨Z1791,Z5416,Z1791,Z1791⟩,⟨(R u36 Z2666 36),(R Z6736 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R Z7255 u82 82),(R u79 Z340 79)⟩,⟨Z1130,Z4878,Z1130,Z1130⟩,⟨Z2003,(R (R Z5745 u96 96) u124 124),Z2003,Z2003⟩,⟨Z2866,(R Z6823 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4116 u76 76) u124 124),(R Z7454 u104 104),(R u79 Z557 79)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5036 u76 76),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2214,Z6063,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z6918 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4458,(R Z7571 u104 104),(R u15 Z735 15)⟩,⟨Z1494,(R Z5211 u96 96),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3680,(R (R Z7195 u82 82) u104 104),(R u1 Z212 1)⟩,⟨Z1025,Z4768,(R Z7751 u104 104),Z1025⟩,⟨(R u36 Z1827 36),(R (R Z5462 u96 96) u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2727 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z379,Z3884,(R Z7287 u82 82),Z379⟩,⟨Z1186,Z4902,Z1186,Z1186⟩,⟨Z2104,(R Z5835 u124 124),Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6842 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4184 u124 124),(R Z7501 u88 88),(R u15 Z634 15)⟩,⟨Z1371,Z5068,Z1371,Z1371⟩,⟨(R u36 Z2250 36),(R Z6142 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3224 u122 122),(R (R Z6952 u88 88) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4530 u96 96),(R Z7613 u104 104),(R u15 Z760 15)⟩,⟨(R u26 Z1511 26),(R Z5290 u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2525 113),Z6559,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7092 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7119,(R u65 Z24 65)⟩,⟨Z939,Z4650,Z7655,Z939⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5341 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6659,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R Z7218 u82 82),(R Z272 u38 38)⟩,⟨Z1080,(R Z4797 u124 124),(R Z7801 u104 104),Z1080⟩,⟨(R Z1896 u38 38),(R Z5605 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6783 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z455,(R Z4008 u96 96),Z7357,Z455⟩,⟨Z1235,(R Z4949 u76 76),Z1235,Z1235⟩,⟨Z2143,Z5939,Z2143,Z2143⟩,⟨(R u58 (R u26 Z2981 26) 58),(R Z6870 u68 68),(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨Z695,Z4304,(R (R Z7524 u88 88) u104 104),Z695⟩,⟨(R u26 Z1405 26),(R Z5116 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2347 u111 111),(R Z6211 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3256 127),(R Z6994 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7142,(R u1 Z41 1)⟩,⟨Z972,Z4726,Z7692,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5394,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6722 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z294,Z3817,(R Z7239 u82 82),Z294⟩,⟨Z1096,(R Z4838 u96 96),Z7849,Z1096⟩,⟨(R u102 Z1970 102),(R Z5727 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),(R Z6806 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4062 u76 76),(R Z7427 u104 104),(R Z510 u90 90)⟩,⟨(R u26 Z1291 26),(R (R Z5004 u76 76) u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2175,(R Z6011 u68 68),Z2175,Z2175⟩,⟨(R u58 Z3087 58),(R Z6902 u82 82),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z719,(R Z4361 u124 124),(R (R Z7549 u88 88) u104 104),Z719⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z6359 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3318,(R Z7040 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z7174 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z988,Z4751,Z7725,Z988⟩,⟨(R Z1813 u100 100),Z5436,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2686,(R (R Z6741 u68 68) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R Z7263 u82 82),(R u79 Z346 79)⟩,⟨Z1155,Z4884,Z1155,Z1155⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5752 u96 96) u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2875,(R Z6827 u68 68),Z2875,Z2875⟩⟩,⟨⟨Z579,Z4130,(R Z7470 u104 104),Z579⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z5041 u76 76),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2224,Z6087,Z2224,Z2224⟩,⟨Z3175,Z6935,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),(R Z4472 u96 96),Z7576,(R u79 Z743 79)⟩,⟨Z1499,Z5221,Z1499,Z1499⟩,⟨(R u112 Z2496 112),Z6482,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3395,Z7065,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3686,(R Z7200 u82 82),(R u65 Z226 65)⟩,⟨Z1051,(R Z4773 u96 96),Z7756,Z1051⟩,⟨(R u36 Z1831 36),Z5488,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2738 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3911,(R Z7300 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1190,(R (R Z4910 u76 76) u96 96),Z1190,Z1190⟩,⟨Z2109,(R Z5841 u124 124),Z2109,Z2109⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6846 u68 68),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4202,(R (R Z7505 u88 88) u104 104),(R u79 Z648 79)⟩,⟨Z1382,Z5073,Z1382,Z1382⟩,⟨(R u36 Z2257 36),Z6150,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3228 u122 122),(R Z6956 u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4541 u96 96),Z7624,(R u15 Z766 15)⟩,⟨Z1515,Z5300,Z1515,Z1515⟩,⟨(R u113 Z2529 113),Z6582,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z7097,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7105,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4548 u96 96) u124 124),Z7639,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1520,Z5311,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R (R Z7206 u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1064,Z4781,Z7764,Z1064⟩,⟨(R u36 Z1836 36),Z5496,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2753,(R (R Z6765 u68 68) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z423 1),(R Z3974 u76 76),(R Z7317 u88 88),(R u1 Z423 1)⟩,⟨Z1195,(R Z4922 u76 76),Z1195,Z1195⟩,⟨Z2121,(R Z5850 u124 124),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6852 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4252,(R Z7510 u88 88),(R u79 Z660 79)⟩,⟨Z1393,Z5081,Z1393,Z1393⟩,⟨Z2295,(R Z6182 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z6972,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7124,(R u65 Z29 65)⟩,⟨Z950,(R Z4668 u124 124),(R Z7670 u104 104),Z950⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5351,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6691,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,(R Z7225 u82 82),(R u102 Z282 102)⟩,⟨Z1085,Z4806,(R Z7821 u104 104),Z1085⟩,⟨(R u102 Z1905 102),(R Z5656 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2792,(R (R Z6794 u68 68) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u26 Z471 26),Z4028,(R Z7398 u88 88),(R u26 Z471 26)⟩,⟨Z1273,(R (R Z4955 u76 76) u96 96),Z1273,Z1273⟩,⟨(R u58 Z2150 58),(R (R Z5974 u68 68) u88 88),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3024 63),(R Z6879 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z704,Z4318,(R Z7529 u88 88),Z704⟩,⟨(R u26 Z1410 26),(R Z5145 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2367,(R Z6226 u82 82),Z2367,Z2367⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7155 u104 104),(R u65 Z66 65)⟩,⟨Z977,(R Z4734 u76 76),Z7702,Z977⟩,⟨(R u102 Z1755 102),(R Z5401 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),(R Z6728 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7244 u82 82),(R u15 Z309 15)⟩,⟨Z1122,(R Z4853 u96 96),Z1122,Z1122⟩,⟨(R u102 Z1975 102),(R Z5735 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),(R Z6815 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4090 u76 76),(R Z7437 u104 104),(R u15 Z519 15)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R Z5011 u76 76) u96 96),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R Z2185 u122 122),Z6030,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4368,(R Z7559 u88 88),(R u15 Z726 15)⟩,⟨Z1478,Z5193,Z1478,Z1478⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6394 u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3324,(R (R Z7046 u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3658,(R Z7185 u82 82),(R u36 Z160 36)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4757 u96 96),Z7736,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z1820 36),Z5447,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6746 u68 68),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z369,Z3875,(R (R Z7274 u82 82) u104 104),Z369⟩,⟨(R Z1176 u88 88),Z4891,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2036 36),Z5822,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2884,(R Z6833 u68 68),Z2884,Z2884⟩⟩,⟨⟨Z589,Z4158,(R Z7489 u88 88),Z589⟩,⟨Z1356,(R (R Z5049 u76 76) u124 124),Z1356,Z1356⟩,⟨(R Z2238 u111 111),(R Z6114 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3197,Z6944,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4502,Z7586,(R u79 Z749 79)⟩,⟨Z1504,(R Z5256 u124 124),Z1504,Z1504⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6534,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3434,(R Z7085 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7111 u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4552 u96 96),(R Z7645 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1546,(R Z5316 u96 96),Z1546,Z1546⟩,⟨(R u113 Z2538 113),(R Z6634 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z249,Z3721,(R (R Z7210 u82 82) u88 88),Z249⟩,⟨Z1072,Z4786,(R Z7779 u104 104),Z1072⟩,⟨(R u36 Z1842 36),Z5502,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2774 u38 38),(R Z6771 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,Z7333,(R u65 Z440 65)⟩,⟨Z1199,(R Z4934 u76 76),Z1199,Z1199⟩,⟨Z2133,(R Z5855 u124 124),Z2133,Z2133⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z6861 u68 68),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z688,(R Z4270 u96 96),(R (R Z7515 u88 88) u104 104),Z688⟩,⟨(R u26 Z1397 26),Z5087,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2326,(R Z6194 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z6982,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R Z7130 u104 104),(R u65 Z34 65)⟩,⟨Z961,(R Z4688 u124 124),Z7678,Z961⟩,⟨Z1630,(R Z5365 u96 96),Z1630,Z1630⟩,⟨Z2594,(R (R Z6714 u68 68) u82 82),Z2594,Z2594⟩⟩,⟨⟨Z287,Z3773,(R (R Z7231 u82 82) u104 104),Z287⟩,⟨Z1089,Z4812,(R Z7827 u104 104),Z1089⟩,⟨(R u102 Z1957 102),Z5681,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),(R (R Z6798 u68 68) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4042 u124 124),(R Z7402 u88 88),(R u26 Z478 26)⟩,⟨(R Z1282 u90 90),(R (R Z4964 u76 76) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u58 Z2156 58),(R Z5994 u68 68),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3056 127),Z6888,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z710,Z4338,(R Z7535 u88 88),Z710⟩,⟨Z1414,Z5169,Z1414,Z1414⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6267 u104 104),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),(R Z7019 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7160,(R u1 Z91 1)⟩,⟨Z981,(R Z4739 u76 76),Z7710,Z981⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2647,(R Z6733 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R (R Z7250 u82 82) u104 104),(R u79 Z331 79)⟩,⟨(R Z1126 u88 88),(R Z4858 u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1998,(R Z5740 u96 96),Z1998,Z1998⟩,⟨(R u127 Z2852 127),(R Z6820 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4104 u76 76),(R Z7446 u104 104),(R u79 Z551 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5033 u76 76),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2205,Z6043,Z2205,Z2205⟩,⟨(R u127 Z3153 127),(R Z6912 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4438,Z7567,(R u15 Z731 15)⟩,⟨Z1482,Z5205,Z1482,Z1482⟩,⟨(R u102 Z2392 102),Z6411,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3372,(R Z7050 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3666,(R Z7191 u82 82),(R u1 Z195 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4765,(R Z7748 u104 104),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u36 Z1824 36),(R Z5457 u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2706 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z376,Z3880,(R Z7281 u82 82),Z376⟩,⟨Z1183,(R Z4896 u124 124),Z1183,Z1183⟩,⟨(R (R Z2054 u38 38) u48 48),Z5827,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R Z2907 u88 88),(R Z6837 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R Z7496 u88 88),(R u15 Z619 15)⟩,⟨Z1366,Z5057,Z1366,Z1366⟩,⟨(R u36 Z2244 36),Z6131,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3218,(R Z6949 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4522 u96 96),Z7595,(R (R u79 Z757 79) u111 111)⟩,⟨Z1508,(R (R Z5266 u96 96) u124 124),Z1508,Z1508⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R Z7089 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7115,(R u65 Z21 65)⟩,⟨Z917,Z4638,Z7649,Z917⟩,⟨(R Z1550 u96 96),Z5324,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6643 u104 104),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨Z264,Z3735,(R Z7215 u82 82),Z264⟩,⟨Z1077,Z4792,Z7794,Z1077⟩,⟨(R Z1892 u38 38),(R Z5600 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6779 u68 68) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R Z7346 u104 104),(R u65 Z449 65)⟩,⟨Z1204,(R (R Z4941 u76 76) u96 96),Z1204,Z1204⟩,⟨(R u58 Z2139 58),Z5867,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z2977 58),(R (R Z6866 u68 68) u104 104),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z692,Z4290,(R Z7520 u88 88),Z692⟩,⟨Z1401,Z5099,Z1401,Z1401⟩,⟨(R Z2343 u111 111),(R (R Z6206 u82 82) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3252 127),Z6989,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7134,(R u1 Z38 1)⟩,⟨Z969,(R Z4702 u124 124),Z7685,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5371 u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6719 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3813,(R Z7235 u82 82),(R u102 Z291 102)⟩,⟨Z1093,Z4835,Z7837,Z1093⟩,⟨(R u102 Z1967 102),Z5706,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,(R (R Z6802 u68 68) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z507 u76 76),(R Z4052 u76 76),(R Z7409 u88 88),(R Z507 u76 76)⟩,⟨Z1287,(R (R Z4989 u76 76) u124 124),Z1287,Z1287⟩,⟨Z2169,(R (R Z6003 u68 68) u104 104),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z6894 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z716,Z4350,(R (R Z7546 u88 88) u104 104),Z716⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5175,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2378 112),Z6339,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7029,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7167,(R u65 Z126 65)⟩,⟨Z985,(R Z4748 u76 76),(R Z7716 u104 104),Z985⟩,⟨Z1808,(R Z5417 u124 124),Z1808,Z1808⟩,⟨(R u36 Z2667 36),(R Z6737 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R (R Z7258 u82 82) u104 104),(R u79 Z341 79)⟩,⟨Z1141,Z4880,Z1141,Z1141⟩,⟨Z2015,(R Z5746 u96 96),Z2015,Z2015⟩,⟨Z2871,(R Z6824 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z562 u76 76),(R Z4118 u76 76),Z7459,(R Z562 u76 76)⟩,⟨(R u26 Z1305 26),(R Z5037 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2217,Z6071,Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z6921,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4466,Z7573,(R u15 Z737 15)⟩,⟨Z1495,Z5215,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6430,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7057,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3682,(R Z7196 u82 82),(R u1 Z213 1)⟩,⟨Z1045,Z4769,(R Z7752 u104 104),Z1045⟩,⟨(R u36 Z1828 36),(R Z5463 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2731 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3885,(R Z7288 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨Z1187,(R Z4903 u124 124),Z1187,Z1187⟩,⟨Z2105,Z5836,Z2105,Z2105⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6843 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z645 79),Z4186,(R Z7502 u88 88),(R u79 Z645 79)⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨(R u36 Z2251 36),(R Z6143 u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3225 u122 122),(R Z6953 u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4532 u96 96),(R Z7614 u104 104),(R u15 Z761 15)⟩,⟨(R u26 Z1512 26),Z5295,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7093 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7120,(R u65 Z25 65)⟩,⟨Z940,Z4652,Z7657,Z940⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5345,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6663,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3745,(R (R Z7220 u82 82) u104 104),(R Z273 u38 38)⟩,⟨Z1081,Z4798,Z7815,Z1081⟩,⟨Z1897,(R (R Z5606 u96 96) u124 124),Z1897,Z1897⟩,⟨(R u102 Z2787 102),(R Z6784 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z459,Z4018,Z7360,Z459⟩,⟨(R u26 Z1236 26),(R (R Z4950 u76 76) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u58 Z2144 58),(R Z5955 u68 68),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z6872 u68 68),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨Z696,(R Z4306 u124 124),(R Z7525 u88 88),Z696⟩,⟨(R u26 Z1406 26),(R Z5127 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2348,(R Z6214 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6996,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7145 u104 104),(R u1 Z42 1)⟩,⟨Z973,Z4728,Z7693,Z973⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5395 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6723 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3823,(R Z7240 u82 82),Z300⟩,⟨Z1100,Z4843,Z1100,Z1100⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5729 u96 96),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6807 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4064 u76 76),Z7429,(R (R Z511 u76 76) u90 90)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R (R Z5005 u76 76) u96 96),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2177,(R Z6015 u68 68),Z2177,Z2177⟩,⟨Z3091,(R (R Z6903 u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z720,(R Z4362 u124 124),(R (R Z7550 u88 88) u104 104),Z720⟩,⟨Z1464,(R Z5185 u124 124),Z1464,Z1464⟩,⟨Z2384,(R Z6363 u88 88),Z2384,Z2384⟩,⟨Z3319,(R Z7041 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7176 u82 82),(R u65 Z130 65)⟩,⟨Z989,Z4752,Z7727,Z989⟩,⟨(R Z1814 u100 100),Z5437,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6742 u68 68),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z349,Z3866,(R (R Z7265 u82 82) u104 104),Z349⟩,⟨Z1167,Z4886,Z1167,Z1167⟩,⟨(R (R Z2025 u104 104) u111 111),Z5817,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2878,(R Z6829 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z585,Z4138,(R Z7471 u104 104),Z585⟩,⟨(R u26 Z1309 26),(R Z5042 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2230,Z6091,Z2230,Z2230⟩,⟨Z3177,Z6936,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4482,Z7578,(R u79 Z744 79)⟩,⟨Z1500,(R Z5236 u96 96),Z1500,Z1500⟩,⟨(R u112 Z2499 112),Z6495,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3397,Z7071,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3688,(R (R Z7202 u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z1052,Z4776,Z7759,Z1052⟩,⟨(R u36 Z1832 36),Z5489,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2739 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z3931 u96 96),(R Z7308 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1191,(R Z4918 u76 76),Z1191,Z1191⟩,⟨Z2110,Z5842,Z2110,Z2110⟩,⟨(R u49 Z2926 49),(R Z6848 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4210 u96 96),(R Z7506 u88 88),(R u79 Z656 79)⟩,⟨Z1388,Z5075,Z1388,Z1388⟩,⟨Z2258,Z6159,Z2258,Z2258⟩,⟨(R Z3229 u122 122),(R Z6957 u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4542 u96 96),Z7633,(R u79 Z786 79)⟩,⟨Z1516,(R Z5301 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6587,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z7098,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7107,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4549 u96 96),Z7640,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1534,(R Z5312 u124 124),Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R (R Z7207 u82 82) u88 88),(R u65 Z239 65)⟩,⟨Z1069,(R Z4782 u124 124),Z7766,Z1069⟩,⟨(R u36 Z1837 36),(R Z5497 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2755,(R Z6767 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z426 1),(R Z3976 u76 76),Z7321,(R u1 Z426 1)⟩,⟨Z1196,(R Z4924 u76 76),Z1196,Z1196⟩,⟨Z2125,Z5851,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z6853 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z669,Z4254,(R Z7512 u88 88),Z669⟩,⟨Z1394,Z5082,Z1394,Z1394⟩,⟨Z2300,(R Z6185 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z6973,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,Z7125,(R u65 Z30 65)⟩,⟨Z951,Z4670,(R Z7671 u104 104),Z951⟩,⟨Z1617,(R Z5352 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2570 113),Z6695,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3765,(R Z7227 u82 82),(R u102 Z283 102)⟩,⟨Z1086,Z4807,(R Z7823 u104 104),Z1086⟩,⟨Z1923,(R Z5660 u96 96),Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R (R Z6795 u68 68) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z472,Z4030,(R Z7399 u88 88),Z472⟩,⟨Z1274,(R Z4959 u76 76),Z1274,Z1274⟩,⟨(R u58 Z2152 58),(R Z5982 u68 68),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u63 Z3025 63),(R Z6881 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z706,Z4322,(R Z7531 u88 88),Z706⟩,⟨Z1411,(R (R Z5146 u96 96) u124 124),Z1411,Z1411⟩,⟨(R (R Z2369 u38 38) u48 48),Z6242,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3265 63),(R Z7009 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7156 u104 104),(R u65 Z68 65)⟩,⟨Z978,(R Z4735 u76 76),Z7703,Z978⟩,⟨(R u102 Z1756 102),Z5402,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2635 113),(R Z6729 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R Z7245 u82 82),(R u15 Z317 15)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4854 u96 96),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5736 u96 96) u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6816 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4096 u76 76),Z7440,(R u15 Z530 15)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5029 u76 76),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R Z2187 u122 122),Z6031,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3140 63),(R Z6908 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R Z7561 u88 88),(R u15 Z727 15)⟩,⟨Z1479,Z5195,Z1479,Z1479⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6395 u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3660,(R Z7186 u82 82),(R u36 Z161 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4760,Z7737,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u36 Z1821 36),(R Z5452 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,(R (R Z6748 u68 68) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z372,Z3877,(R (R Z7275 u82 82) u104 104),Z372⟩,⟨(R Z1177 u88 88),(R Z4892 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2037 36),Z5823,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2886,(R Z6834 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z590,Z4160,(R Z7490 u88 88),Z590⟩,⟨Z1361,(R (R Z5054 u76 76) u124 124),Z1361,Z1361⟩,⟨(R Z2240 u111 111),Z6118,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3201,(R Z6946 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),(R Z4506 u124 124),(R Z7590 u104 104),(R u79 Z751 79)⟩,⟨(R u26 Z1505 26),(R Z5260 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6535,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3436,(R Z7086 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7112,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4622,Z7646,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5319,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6635 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z258,Z3722,(R (R Z7211 u82 82) u88 88),Z258⟩,⟨Z1074,Z4787,(R Z7780 u104 104),Z1074⟩,⟨(R u36 Z1843 36),(R Z5506 u124 124),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2775,(R (R Z6772 u68 68) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z3988,Z7334,(R u65 Z441 65)⟩,⟨Z1200,(R (R Z4935 u76 76) u124 124),Z1200,Z1200⟩,⟨Z2134,Z5856,Z2134,Z2134⟩,⟨(R u58 Z2971 58),(R (R Z6863 u68 68) u104 104),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨Z689,(R Z4272 u96 96),(R Z7517 u88 88),Z689⟩,⟨(R u26 Z1398 26),Z5089,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2338,(R Z6195 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6983,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7131,Z35⟩,⟨Z965,Z4690,Z7679,Z965⟩,⟨Z1631,(R Z5366 u96 96),Z1631,Z1631⟩,⟨(R u49 Z2597 49),(R Z6716 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3774,(R Z7232 u82 82),(R u102 Z288 102)⟩,⟨Z1090,(R Z4827 u96 96),(R Z7828 u104 104),Z1090⟩,⟨(R u102 Z1958 102),Z5688,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z492,(R Z4044 u124 124),(R (R Z7404 u88 88) u104 104),Z492⟩,⟨(R Z1283 u90 90),(R Z4965 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2163,(R Z5995 u68 68),Z2163,Z2163⟩,⟨(R u127 Z3057 127),Z6889,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z711,Z4340,(R Z7536 u88 88),Z711⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5170 u124 124),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2375 112),(R Z6294 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3271 63),(R Z7020 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7163,(R u1 Z92 1)⟩,⟨Z982,(R (R Z4740 u76 76) u96 96),(R Z7713 u104 104),Z982⟩,⟨(R u36 Z1770 36),(R Z5410 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2659 36),(R (R Z6734 u68 68) u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3856,(R Z7252 u82 82),(R u79 Z334 79)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4876,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2001,(R (R Z5741 u96 96) u124 124),Z2001,Z2001⟩,⟨Z2855,(R Z6821 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z555 79),(R Z4110 u76 76),Z7448,(R u79 Z555 79)⟩,⟨(R u26 Z1302 26),(R (R Z5034 u76 76) u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2209,(R Z6046 u88 88),Z2209,Z2209⟩,⟨(R u127 Z3154 127),(R Z6914 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4442,Z7568,(R u15 Z732 15)⟩,⟨Z1490,(R Z5206 u124 124),Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z6414,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3375,(R Z7051 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3668,(R Z7192 u82 82),(R u1 Z200 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4766 u124 124),(R Z7749 u104 104),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z1825 36),(R Z5458 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2707 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z377,Z3881,(R Z7284 u82 82),Z377⟩,⟨Z1184,Z4897,Z1184,Z1184⟩,⟨Z2083,(R Z5830 u124 124),Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6839 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R Z7497 u88 88),(R u15 Z621 15)⟩,⟨Z1369,Z5061,Z1369,Z1369⟩,⟨Z2245,Z6135,Z2245,Z2245⟩,⟨Z3219,(R Z6950 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z758,(R Z4524 u96 96),(R Z7598 u104 104),Z758⟩,⟨Z1509,(R Z5267 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z6551,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7090 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7116,(R u65 Z22 65)⟩,⟨Z922,(R Z4642 u124 124),Z7650,Z922⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5325 u124 124),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6647 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,(R Z7216 u82 82),(R Z270 u38 38)⟩,⟨Z1078,Z4793,(R Z7798 u104 104),Z1078⟩,⟨(R Z1893 u38 38),(R Z5601 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6781 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,Z7351,(R u65 Z450 65)⟩,⟨Z1205,(R Z4945 u76 76),Z1205,Z1205⟩,⟨Z2141,(R Z5868 u124 124),Z2141,Z2141⟩,⟨(R u58 (R u26 Z2978 26) 58),(R (R Z6867 u68 68) u104 104),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨Z693,Z4294,(R Z7522 u88 88),Z693⟩,⟨Z1403,(R Z5100 u124 124),Z1403,Z1403⟩,⟨(R Z2344 u111 111),(R (R Z6207 u82 82) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3253 127),Z6990,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7138 u104 104),(R u1 Z39 1)⟩,⟨Z970,Z4706,Z7688,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6720 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3814,(R Z7236 u82 82),(R u102 Z292 102)⟩,⟨Z1094,(R Z4836 u124 124),Z7838,Z1094⟩,⟨(R u102 Z1968 102),(R Z5725 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),(R (R Z6803 u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4054 u76 76),Z7412,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1289 26),(R Z4999 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2171,(R Z6007 u68 68),Z2171,Z2171⟩,⟨(R u58 Z3085 58),Z6895,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z717,Z4358,(R (R Z7547 u88 88) u104 104),Z717⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5177,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u102 Z2379 102),(R Z6350 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7034,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7168,(R u65 Z127 65)⟩,⟨Z986,(R (R Z4749 u76 76) u124 124),Z7718,Z986⟩,⟨Z1809,(R Z5432 u96 96),Z1809,Z1809⟩,⟨Z2669,(R Z6738 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z343 79),Z3862,(R Z7260 u82 82),(R u79 Z343 79)⟩,⟨Z1153,(R Z4881 u124 124),Z1153,Z1153⟩,⟨Z2016,(R (R Z5750 u96 96) u124 124),Z2016,Z2016⟩,⟨Z2872,(R Z6825 u68 68),Z2872,Z2872⟩⟩,⟨⟨Z569,(R Z4120 u76 76),(R Z7461 u104 104),Z569⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5039 u76 76),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2218,(R Z6075 u104 104),Z2218,Z2218⟩,⟨(R u127 Z3165 127),(R Z6932 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4468,Z7574,(R u15 Z741 15)⟩,⟨Z1496,Z5219,Z1496,Z1496⟩,⟨(R u112 Z2492 112),Z6455,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3393,Z7058,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3683,(R Z7197 u82 82),(R u65 Z221 65)⟩,⟨Z1046,Z4771,Z7754,Z1046⟩,⟨(R u36 Z1829 36),Z5481,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2732 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3886,(R Z7290 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1188,(R Z4905 u76 76),Z1188,Z1188⟩,⟨Z2107,(R Z5837 u124 124),Z2107,Z2107⟩,⟨Z2912,(R Z6844 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z646 79),Z4188,(R Z7503 u88 88),(R u79 Z646 79)⟩,⟨Z1376,(R Z5071 u124 124),Z1376,Z1376⟩,⟨Z2252,Z6146,Z2252,Z2252⟩,⟨(R Z3226 u122 122),(R Z6954 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4534 u96 96),(R Z7615 u104 104),(R u15 Z763 15)⟩,⟨(R u26 Z1513 26),(R Z5296 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2527 113),(R Z6574 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z7095,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7121 u104 104),(R u65 Z26 65)⟩,⟨Z941,Z4654,Z7662,Z941⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5346,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6667,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨Z275,Z3746,(R Z7222 u82 82),Z275⟩,⟨Z1082,Z4800,(R Z7818 u104 104),Z1082⟩,⟨(R u102 Z1899 102),(R Z5607 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2789 102),(R (R Z6786 u68 68) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z460,Z4020,(R Z7378 u104 104),Z460⟩,⟨(R u26 Z1241 26),(R Z4951 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2145,(R Z5959 u68 68),Z2145,Z2145⟩,⟨(R u58 Z2986 58),(R Z6875 u68 68),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z697,(R Z4308 u124 124),(R Z7526 u88 88),Z697⟩,⟨(R u26 Z1407 26),Z5135,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2354,(R Z6218 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z6998,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7152 u104 104),(R u1 Z43 1)⟩,⟨Z974,(R Z4730 u124 124),Z7694,Z974⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5396,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3826,(R (R Z7241 u82 82) u104 104),(R u15 Z302 15)⟩,⟨Z1110,Z4848,Z1110,Z1110⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5730 u96 96) u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6808 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,(R Z4074 u76 76),Z7431,Z512⟩,⟨(R u26 Z1293 26),(R (R Z5006 u76 76) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2180,(R Z6018 u68 68),Z2180,Z2180⟩,⟨Z3096,(R Z6904 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z721,(R Z4363 u124 124),(R Z7553 u88 88),Z721⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z6371 u88 88),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3320,(R Z7042 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3651,(R Z7177 u82 82),(R Z139 u68 68)⟩,⟨Z990,Z4753,Z7730,Z990⟩,⟨(R Z1815 u100 100),Z5440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u124 124),(R Z6743 u68 68),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z353,Z3868,(R Z7270 u82 82),Z353⟩,⟨Z1168,(R Z4887 u124 124),Z1168,Z1168⟩,⟨(R (R Z2027 u104 104) u111 111),Z5818,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2880,(R Z6830 u68 68),Z2880,Z2880⟩⟩,⟨⟨Z586,Z4142,(R Z7472 u104 104),Z586⟩,⟨Z1341,(R (R Z5045 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2235,(R Z6102 u82 82),Z2235,Z2235⟩,⟨(R u58 Z3194 58),Z6937,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z745 79),Z4486,(R Z7581 u104 104),(R u79 Z745 79)⟩,⟨(R u26 Z1501 26),(R Z5245 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6506 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3399,(R Z7082 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3694,(R (R Z7203 u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1053,Z4777,Z7760,Z1053⟩,⟨(R u36 Z1833 36),Z5491,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2743 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3943,(R Z7309 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1192,(R (R Z4919 u76 76) u124 124),Z1192,Z1192⟩,⟨Z2112,Z5844,Z2112,Z2112⟩,⟨(R u49 Z2932 49),(R (R Z6849 u68 68) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4222,(R Z7507 u88 88),(R u79 Z657 79)⟩,⟨Z1389,Z5076,Z1389,Z1389⟩,⟨(R u36 Z2262 36),(R Z6170 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3232 63),Z6959,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4543 u96 96),Z7634,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u26 Z1517 26),Z5304,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2531 113),Z6590,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7100 u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7108,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4550 u96 96),Z7641,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1535,Z5314,Z1535,Z1535⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3718,(R (R (R Z7208 u82 82) u88 88) u104 104),Z244⟩,⟨Z1070,Z4783,(R Z7777 u104 104),Z1070⟩,⟨(R u36 Z1838 36),Z5498,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2764,(R Z6769 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R Z7325 u104 104),(R u65 Z434 65)⟩,⟨Z1197,(R (R Z4926 u76 76) u96 96),Z1197,Z1197⟩,⟨Z2130,(R Z5852 u124 124),Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z6854 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z671,Z4262,(R Z7513 u88 88),Z671⟩,⟨(R u26 Z1395 26),Z5085,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2318,(R Z6186 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z6975 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,Z7126,(R u65 Z31 65)⟩,⟨Z952,Z4672,Z7673,Z952⟩,⟨Z1627,Z5356,Z1627,Z1627⟩,⟨(R u113 Z2573 113),Z6703,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z284,Z3769,(R Z7228 u82 82),Z284⟩,⟨Z1087,Z4810,(R Z7824 u104 104),Z1087⟩,⟨(R u102 Z1955 102),(R Z5662 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2794,(R (R Z6796 u68 68) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u26 Z473 26),Z4038,(R Z7400 u88 88),(R u26 Z473 26)⟩,⟨Z1277,(R Z4960 u76 76),Z1277,Z1277⟩,⟨(R u58 Z2153 58),(R Z5990 u68 68),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z708,(R Z4326 u96 96),(R (R Z7532 u88 88) u104 104),Z708⟩,⟨Z1412,(R Z5147 u96 96),Z1412,Z1412⟩,⟨(R (R Z2370 u38 38) u48 48),Z6246,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R Z7017 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7158,(R u65 Z70 65)⟩,⟨Z979,(R Z4736 u76 76),(R Z7705 u104 104),Z979⟩,⟨(R u102 Z1757 102),Z5405,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2636 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R Z7246 u82 82),(R u15 Z320 15)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4856 u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z1977,(R Z5737 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6818 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),Z7441,(R u15 Z531 15)⟩,⟨(R u26 Z1299 26),(R Z5030 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2188 u122 122),(R Z6034 u82 82),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3151 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4426 u96 96),(R Z7562 u88 88),(R u15 Z728 15)⟩,⟨Z1480,(R Z5197 u96 96),Z1480,Z1480⟩,⟨(R u112 Z2390 112),Z6402,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R Z7048 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z162,Z3661,(R (R Z7188 u82 82) u88 88),Z162⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4761,Z7738,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z1822 36),Z5453,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z374,Z3878,(R (R Z7276 u82 82) u104 104),Z374⟩,⟨(R Z1179 u88 88),Z4893,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2040,Z5825,Z2040,Z2040⟩,⟨Z2896,(R Z6835 u68 68),Z2896,Z2896⟩⟩,⟨⟨Z591,Z4162,(R Z7491 u88 88),Z591⟩,⟨Z1363,(R Z5055 u76 76),Z1363,Z1363⟩,⟨(R Z2241 u111 111),Z6122,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3212,(R Z6947 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z752 79),Z4510,Z7592,(R u79 Z752 79)⟩,⟨(R u26 Z1506 26),(R Z5261 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),(R Z6542 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z7087 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7113,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4626,Z7647,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5320,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2541,(R Z6639 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z259,Z3724,(R (R Z7212 u82 82) u88 88),Z259⟩,⟨Z1075,(R Z4788 u96 96),Z7788,Z1075⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R Z6776 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R Z7336 u104 104),(R u65 Z446 65)⟩,⟨Z1201,(R Z4937 u76 76),Z1201,Z1201⟩,⟨Z2135,(R Z5862 u124 124),Z2135,Z2135⟩,⟨(R u58 (R u26 Z2972 26) 58),(R (R Z6864 u68 68) u104 104),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨Z690,Z4282,(R Z7518 u88 88),Z690⟩,⟨Z1399,(R Z5091 u96 96),Z1399,Z1399⟩,⟨Z2340,(R Z6198 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z6984,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7132,(R u1 Z36 1)⟩,⟨Z966,Z4692,Z7680,Z966⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5367 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6717 u68 68) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3794,(R Z7233 u82 82),(R u102 Z289 102)⟩,⟨Z1091,Z4831,(R Z7830 u104 104),Z1091⟩,⟨(R u102 Z1959 102),Z5690,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2799 102),(R (R Z6800 u68 68) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z503,Z4046,(R Z7406 u88 88),Z503⟩,⟨(R Z1285 u90 90),(R (R Z4980 u76 76) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2164,(R Z5999 u68 68),Z2164,Z2164⟩,⟨(R u127 Z3061 127),Z6890,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z714,Z4341,(R Z7537 u88 88),Z714⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5171,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6302,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3273 63),Z7023,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z7164,(R u1 Z102 1)⟩,⟨Z983,(R Z4744 u76 76),(R Z7714 u104 104),Z983⟩,⟨(R u36 Z1772 36),(R Z5415 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2664 36),(R Z6735 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7254 u82 82),(R u79 Z335 79)⟩,⟨Z1129,Z4877,Z1129,Z1129⟩,⟨Z2002,(R Z5742 u96 96),Z2002,Z2002⟩,⟨Z2859,(R (R Z6822 u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4114 u76 76) u124 124),Z7451,(R u79 Z556 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5035 u76 76),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2212,Z6059,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z6915 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4450,Z7569,(R u15 Z734 15)⟩,⟨Z1491,Z5207,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6422 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7054 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3670,(R Z7193 u82 82),(R u1 Z201 1)⟩,⟨Z1023,Z4767,(R Z7750 u104 104),Z1023⟩,⟨(R u36 Z1826 36),(R Z5461 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2719 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z378,Z3882,(R Z7285 u82 82),Z378⟩,⟨Z1185,(R Z4901 u124 124),Z1185,Z1185⟩,⟨Z2084,Z5831,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6841 u68 68) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R Z7498 u88 88),(R u15 Z622 15)⟩,⟨Z1370,(R Z5062 u96 96),Z1370,Z1370⟩,⟨Z2246,Z6139,Z2246,Z2246⟩,⟨Z3223,(R Z6951 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z759 15),(R Z4528 u96 96),(R Z7612 u104 104),(R u15 Z759 15)⟩,⟨Z1510,Z5285,Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6555,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z7091 u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7118,(R u65 Z23 65)⟩,⟨Z938,Z4646,(R Z7653 u104 104),Z938⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5326,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6655,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R Z271 u38 38),Z3741,(R Z7217 u82 82),(R Z271 u38 38)⟩,⟨Z1079,Z4796,(R Z7800 u104 104),Z1079⟩,⟨(R Z1894 u38 38),(R Z5602 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z6782 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),(R Z4006 u96 96),(R Z7355 u104 104),(R u65 Z452 65)⟩,⟨Z1208,(R Z4946 u76 76),Z1208,Z1208⟩,⟨(R u58 Z2142 58),(R Z5872 u124 124),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 (R u26 Z2980 26) 58),(R Z6869 u68 68),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨Z694,Z4302,(R Z7523 u88 88),Z694⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨(R Z2345 u111 111),(R Z6210 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3254 127),Z6992,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7140,(R u1 Z40 1)⟩,⟨Z971,(R Z4722 u124 124),(R Z7690 u104 104),Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5392,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6721 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3816,(R Z7238 u82 82),(R u102 Z293 102)⟩,⟨Z1095,Z4837,Z7846,Z1095⟩,⟨(R u102 Z1969 102),(R Z5726 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),(R (R Z6804 u68 68) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4058 u76 76),Z7423,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1290 26),(R (R Z5000 u76 76) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2173,(R Z6010 u68 68),Z2173,Z2173⟩,⟨(R u58 Z3086 58),Z6897,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z718,Z4360,(R (R Z7548 u88 88) u104 104),Z718⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5178,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u102 Z2382 102),(R Z6354 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3317,(R (R Z7039 u82 82) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7170,(R u65 Z128 65)⟩,⟨Z987,(R Z4750 u76 76),Z7724,Z987⟩,⟨(R Z1812 u100 100),Z5435,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,(R Z6739 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R Z7262 u82 82),(R u79 Z344 79)⟩,⟨Z1154,Z4882,Z1154,Z1154⟩,⟨Z2022,(R Z5751 u96 96),Z2022,Z2022⟩,⟨Z2874,(R Z6826 u68 68),Z2874,Z2874⟩⟩,⟨⟨Z576,Z4126,(R Z7469 u104 104),Z576⟩,⟨(R u58 (R u26 Z1307 26) 58),(R (R Z5040 u76 76) u124 124),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2219,Z6079,Z2219,Z2219⟩,⟨(R u127 Z3166 127),Z6934,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4470 u96 96),Z7575,(R u79 Z742 79)⟩,⟨Z1497,(R Z5220 u124 124),Z1497,Z1497⟩,⟨(R u112 Z2493 112),(R Z6467 u104 104),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3394,(R Z7061 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,(R Z7199 u82 82),(R u65 Z225 65)⟩,⟨Z1048,Z4772,Z7755,Z1048⟩,⟨(R u36 Z1830 36),(R Z5486 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3895,Z7296,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1189,(R Z4906 u76 76),Z1189,Z1189⟩,⟨Z2108,Z5838,Z2108,Z2108⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6845 u68 68),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4194,(R Z7504 u88 88),(R u79 Z647 79)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨(R u36 Z2256 36),Z6147,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3227,(R Z6955 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),(R Z4536 u96 96),(R Z7616 u104 104),(R u15 Z764 15)⟩,⟨Z1514,Z5297,Z1514,Z1514⟩,⟨(R u113 Z2528 113),(R Z6575 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z7096,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,Z7122,(R u65 Z27 65)⟩,⟨Z948,Z4661,(R Z7667 u104 104),Z948⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5349,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6675,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u102 Z277 102),Z3747,(R Z7223 u82 82),(R u102 Z277 102)⟩,⟨Z1083,(R Z4802 u96 96),(R Z7819 u104 104),Z1083⟩,⟨(R u102 Z1900 102),(R Z5650 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R Z6791 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u26 Z462 26),Z4022,(R Z7380 u104 104),(R u26 Z462 26)⟩,⟨(R u26 Z1242 26),(R Z4953 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u58 Z2146 58),(R (R Z5962 u68 68) u82 82),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3018,(R Z6876 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z702,Z4310,(R Z7527 u88 88),Z702⟩,⟨(R u26 Z1408 26),Z5137,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2355,(R Z6222 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z6999,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7153 u104 104),(R u1 Z44 1)⟩,⟨Z975,(R Z4732 u124 124),Z7695,Z975⟩,⟨Z1712,Z5398,Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6726 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3827,(R Z7242 u82 82),(R u15 Z305 15)⟩,⟨Z1111,(R Z4851 u96 96),Z1111,Z1111⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5731 u96 96),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6811 u68 68) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4078 u76 76) u96 96),Z7434,(R u15 Z517 15)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z5009 u76 76) u96 96),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R Z2183 u122 122),(R Z6019 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3124,(R Z6905 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z722,(R Z4364 u124 124),(R Z7557 u88 88),Z722⟩,⟨Z1470,(R Z5190 u124 124),Z1470,Z1470⟩,⟨(R u112 Z2386 112),(R (R Z6375 u88 88) u104 104),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,(R Z7043 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3652,(R Z7179 u82 82),(R u36 Z150 36)⟩,⟨Z995,Z4755,(R Z7734 u104 104),Z995⟩,⟨Z1817,(R Z5441 u124 124),Z1817,Z1817⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6744 u68 68),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z365,Z3873,(R (R Z7272 u82 82) u104 104),Z365⟩,⟨Z1171,Z4888,Z1171,Z1171⟩,⟨(R (R Z2028 u104 104) u111 111),Z5820,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2881,(R Z6831 u68 68),Z2881,Z2881⟩⟩,⟨⟨Z587,(R Z4146 u96 96),Z7481,Z587⟩,⟨Z1343,(R Z5046 u76 76),Z1343,Z1343⟩,⟨(R Z2236 u111 111),Z6106,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u58 Z3195 58),(R Z6939 u104 104),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z747 79),Z4490,Z7583,(R u79 Z747 79)⟩,⟨Z1502,Z5251,Z1502,Z1502⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6507 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3432,(R Z7083 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,(R (R Z7204 u82 82) u88 88),(R u65 Z233 65)⟩,⟨Z1058,Z4778,Z7761,Z1058⟩,⟨(R u36 Z1834 36),(R Z5492 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3951,(R Z7311 u88 88),Z406⟩,⟨Z1193,(R Z4920 u76 76),Z1193,Z1193⟩,⟨Z2113,(R Z5845 u124 124),Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R Z6850 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4230,(R Z7508 u88 88),(R u79 Z658 79)⟩,⟨Z1390,(R Z5077 u96 96),Z1390,Z1390⟩,⟨(R u112 Z2269 112),(R Z6174 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u63 Z3234 63),(R Z6964 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4544 u96 96),(R Z7636 u104 104),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u26 Z1518 26),(R Z5305 u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2532 113),Z6591,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7102,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33386 ok33386)
