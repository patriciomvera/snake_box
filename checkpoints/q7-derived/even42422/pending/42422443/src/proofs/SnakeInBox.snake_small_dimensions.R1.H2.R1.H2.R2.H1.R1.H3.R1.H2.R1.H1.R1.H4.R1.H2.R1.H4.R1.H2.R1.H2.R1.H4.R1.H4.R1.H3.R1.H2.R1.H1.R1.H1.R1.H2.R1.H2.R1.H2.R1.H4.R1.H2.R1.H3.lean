import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s29063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 7674737345251296985138) (lf 90117)) (node (lf 6715398561535624495238) (lf 8264925063722461151272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 120959097602084) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250187) (lf 7748299120674179547148) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368171745412) (lf 783718705078321192) (lf 9003002007648207601732) (lf 92368171745412)) (node (lf 62126769446953) (lf 864791191529979958) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211795902611) (lf 882806688410271800) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896633) (lf 6936741465019331723284) (lf 16577896633) (lf 16577896633))) (node (node (lf 936828446616682632) (lf 1135024766928781398) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953443865) (lf 981901274516242516) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272537) (lf 990906280049344592) (lf 6510272537) (lf 6510272537)) (node (lf 2023647) (lf 891806189405683748) (lf 2023647) (lf 2023647))) (node (node (lf 14832607393) (lf 9298113855443775946768) (lf 14832607393) (lf 14832607393)) (node (lf 680003) (lf 990868890211549196) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 8117315064743311228936) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 846770192460939306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3187075) (lf 9002857885863061717048) (lf 1597579)) (node (lf 10920724719606218145800) (lf 1008898681950797864) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967751) (lf 93464864096298) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 909804095509233676) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 1008913530592428078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623061) (lf 1135009369001164858) (lf 3825623061) (lf 3825623061)) (node (lf 51132995625029) (lf 1004411581171810364) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 7674647256766074994708) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 981863889643962384) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 74773166325768) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 1098999263142862940) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248821441) (lf 990889780730806308) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 864786790262095896) (lf 778255) (lf 778255)) (node (lf 56630687883271) (lf 860285395295158292) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876131) (lf 6936777487219280986120) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 1098976173398310960) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 8707800052675719594040) (lf 10000343173)) (node (lf 102816082649227) (lf 819750794793762862) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 107764957872176) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 7748479264659274694668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 102265521045562) (lf 1140973575) (lf 1140973575)) (node (lf 7852236821) (lf 1008911877164236864) (lf 7852236821) (lf 7852236821)) (node (lf 121510330785989) (lf 936856481008582724) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180221) (lf 7674692292762348781588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 783705505100316688) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 936823495659749384) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767885) (lf 666607514057605128) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293453) (lf 1098981670956531748) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 105558217064472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383241) (lf 945837291984273428) (lf 5436383241) (lf 5436383241)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517)) (node (lf 3391821) (lf 1062957271447273520) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 92369915805720) (lf 7453376426261984362564) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 95665028431918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085573265) (lf 860288695843356722) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398541) (lf 123158389325900) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968320663) (lf 1135024762163740748) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 8707773011286746021908) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 8265006115321614434320) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 76972189679628) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 801715503818375176) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 801731996492890150) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 963886874261880856) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 122607894986788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 8707773004689676255240) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 7674674294856513683506) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 7674755359649806499890) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 819747496258879528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 129749620613156) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 801717702841630732) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 1008898686447255592) (lf 9003074066341757288518) (lf 2885787659)) (node (lf 1466419) (lf 1008906378532192310) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1004411580903374904) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007225) (lf 801722100888240148) (lf 2007225) (lf 2007225))) (node (node (lf 1204243) (lf 123156241973344) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 9298140915524447191126) (lf 12953526441) (lf 12953526441)) (node (lf 696345) (lf 1062963868517261392) (lf 696345) (lf 696345)) (node (lf 9445859000902036996286) (lf 107756703318052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832607373) (lf 1008885488885170192) (lf 14832607373) (lf 14832607373)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 9002776794681489833992) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 6936777505910978658346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7748515317645549535288) (lf 1089541)) (node (lf 12416524425) (lf 927833889731887144) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717199) (lf 891817740988891178) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 6789203536828359393292) (lf 16040714415) (lf 16040714415))) (node (node (lf 1207006482650996746) (lf 837769597188259894) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 7852236851) (lf 981890277923455040) (lf 7852236851) (lf 7852236851)) (node (lf 46734814781461) (lf 936852082962071612) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 6936804515414115024916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677893637) (lf 6420223621556246741008) (lf 1677893637) (lf 1677893637)) (node (lf 138001260044443) (lf 860285394489851912) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675210) (lf 5460866824533992112136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 882806686598234148) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1008901980485435416) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 1004403881905946644) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 7748434226463977652232) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 909828284765110320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 89619861962768) (lf 8707854095871248138296) (lf 13221666949)) (node (lf 15906201741) (lf 8264979110216524578862) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412305) (lf 111057050353712) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 7748515293456293724172) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 954870336271843392) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 963883575726948428) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1004423676336767044) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224653501) (lf 9002857866071852417044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677893641) (lf 783705507516235792) (lf 1677893641) (lf 1677893641)) (node (lf 1581245) (lf 1062924286098661384) (lf 1581245) (lf 1581245)) (node (lf 105181121531399715726983244) (lf 6567707497755597504520) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3490065) (lf 945863679390810148) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 105560632983576) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1062930883168428052) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 8707709954294892953608) (lf 1876165) (lf 1876165)) (node (lf 3490127) (lf 990902974870536240) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541129293831) (lf 107215269134360) (lf 7674755369545411149892) (lf 22541129293831)) (node (lf 855780147877691534) (lf 8265096203806836424750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329751184) (lf 882803389875388466) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023543) (lf 81367081975828) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 1008919577168183374) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 1135030259721961548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 936859785985917002) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 8117513229723985657876) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 954842291477512208) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 860290892316508172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778331) (lf 891787497707962376) (lf 778331) (lf 778331)) (node (lf 3309863) (lf 936839987327270950) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 981902372551442456) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 107764957872164) (lf 51132727140427) (lf 51132727140427)) (node (lf 1876137) (lf 8707854069482969071624) (lf 1876137) (lf 1876137)) (node (lf 3277149) (lf 9002839868166017318962) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 7748569357542543196210) (lf 1335429)) (node (lf 22542605918217) (lf 864783492532666408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 860285396503117862) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 909804095509135372) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403029131) (lf 837765199141748782) (lf 9003074068540780544074) (lf 10403029131)) (node (lf 133603213598867) (lf 864793388137316410) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 990896933730746424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615707) (lf 936830091722620948) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 756683904919994384) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 9298167939321234718810) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 1004423677276291154) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 134148203610148) (lf 8657969249) (lf 8657969249))) (node (node (lf 990895282853200012) (lf 864783491727163416) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 125358554259650) (lf 81370236092436) (lf 125358554259650) (lf 125358554259650)) (node (lf 876647) (lf 882780298319101960) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 7305739408983605051434) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7453376419664914595896) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 9298113868637915480104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 990896932791222314) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 7231952416195958210572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731940491) (lf 1008906383028650038) (lf 9731940491) (lf 9731940491)) (node (lf 4094107685) (lf 9298086860234290741312) (lf 4094107685) (lf 4094107685)) (node (lf 6241820693) (lf 1098981670956818492) (lf 6241820693) (lf 6241820693)) (node (lf 68726792364093) (lf 7674674278363839266836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295408773) (lf 7822176171160722800656) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 860290892048072712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 6789032397843495747592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 945857082320945188) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 100060658843672) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004410478975811604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 6936804508817045258248) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 882808885621522480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 963859940119330832) (lf 7674728343549600366652) (lf 4764803079)) (node (lf 15839084684) (lf 7822284274044454305838) (lf 15839084684) (lf 15839084684)) (node (lf 5436448785) (lf 115455096930352) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 7674755338759085572108) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 963886874261880908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 1098986074036666436) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664395965) (lf 7748515297854340235284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 819734304535265296) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1099000913752653832) (lf 532543) (lf 532543)) (node (lf 139103322218715) (lf 7305577260705321746440) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490073) (lf 936857579513495588) (lf 3490073) (lf 3490073))) (node (node (lf 1581217) (lf 117653516156952) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 122606686879780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455)) (node (lf 3227987) (lf 990907372917112880) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2751602697) (lf 13086851096) (lf 9002920942854914785348) (lf 2751602697)) (node (lf 8781505959233624260750) (lf 981880383795314734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 936846585403932722) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023639) (lf 882786895388770324) (lf 2023639) (lf 2023639))) (node (node (lf 114908697059469) (lf 1008922875703066708) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 954876378217087054) (lf 3825655849) (lf 3825655849)) (node (lf 999917328870719638) (lf 990902981514461258) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 9003074038853966594068) (lf 2105583) (lf 2105583))) (node (node (lf 12684845197) (lf 79172354015248) (lf 12684845197) (lf 12684845197)) (node (lf 869299194305118368) (lf 891789698409218060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827035) (lf 1062924286098178056) (lf 1827035) (lf 1827035)) (node (lf 3244331) (lf 6936777503711955402790) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952419553314) (lf 1135026961187029016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551710789) (lf 108858027065380) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 666609713886167052) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 9002857882564526833714) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 9003001997752602951730) (lf 1335431)) (node (lf 31339370061861) (lf 9298023796645367906344) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 1004423674323501094) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6567788564747913576460) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 954858789453594670) (lf 9003002015344788996178) (lf 13624270987)) (node (lf 1089973376418857106) (lf 1008908577555447866) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820755) (lf 882810542942093372) (lf 6241820755) (lf 6241820755)) (node (lf 16980599019) (lf 6936777493816350752788) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 864770297587499024) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 860268901815189512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1062970471157170268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050849) (lf 891810587452260388) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 1008898681950502936) (lf 270351) (lf 270351)) (node (lf 1026937276495052932) (lf 860280997248581652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 990866690986606600) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 828760191729549360) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 89619861536784) (lf 8117477220718175928376) (lf 2483200005)) (node (lf 15772016811) (lf 1008898683024703528) (lf 15772016811) (lf 15772016811)) (node (lf 5436465229) (lf 105015306240048) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 8117396131735627300876) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 878307492936286266) (lf 1187981) (lf 1187981)) (node (lf 7852204069) (lf 9298113881832055013440) (lf 7852204069) (lf 7852204069)) (node (lf 64327672045637) (lf 909834889686761540) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672121417788) (lf 9002839851673342902292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 9297915697060171284496) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 1004410478170505224) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 7674476113383164837896) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 882808885621522468) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 1135007169977434136) (lf 1564823) (lf 1564823)) (node (lf 663623) (lf 909808494965243924) (lf 663623) (lf 663623)) (node (lf 7852630117) (lf 7674674271766769500168) (lf 7852630117) (lf 7852630117)) (node (lf 3244363) (lf 909834881834975280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 7674737350748855124028) (lf 11208302727)) (node (lf 26941189349415) (lf 9298023799943902789678) (lf 26941189349415) (lf 26941189349415)) (node (lf 7584096337) (lf 122610311200816) (lf 7584096337) (lf 7584096337)) (node (lf 13724936101522781798484) (lf 8117504218126684389388) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 116553870311459) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1135023662652096588) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 909835982755938374) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513900345000124) (lf 7453376399873705295892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269907) (lf 9297996761853464100880) (lf 1269907) (lf 1269907)) (node (lf 1581247) (lf 76972189581324) (lf 1581247) (lf 1581247)) (node (lf 16980353243) (lf 9002677715489687502856) (lf 16980353243) (lf 16980353243)) (node (lf 3178789) (lf 1062963868517138468) (lf 3178789) (lf 3178789))) (node (node (lf 15101075617) (lf 138546787221528) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 6375735332) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892551) (lf 9002893888271801679880) (lf 1892551) (lf 1892551)) (node (lf 3211609) (lf 6936804531906789441586) (lf 3211609) (lf 3211609)))) (node (node (node (lf 92918464454789) (lf 123156241842200) (lf 8117513256112264724548) (lf 92918464454789)) (node (lf 35737416622097) (lf 837769591349788726) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 1098983324385181746) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 1098959680723779604) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817677) (lf 1008923975214694486) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772715033) (lf 8043744303011894837332) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272597) (lf 1062960569982378058) (lf 6510272597) (lf 6510272597)) (node (lf 2056431) (lf 936839987327189028) (lf 2056431) (lf 2056431))) (node (node (lf 12684894357) (lf 927820695592353808) (lf 12684894357) (lf 12684894357)) (node (lf 1153027620231119008) (lf 936825694683004940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321745) (lf 6789149491433807593480) (lf 6510321745) (lf 6510321745)) (node (lf 3408175) (lf 7231952430489609371686) (lf 3408175) (lf 3408175))) (node (node (lf 96218610196615) (lf 6862972514117985091624) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710733) (lf 114355585286180) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 7748515314347014651954) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 7748524321546269409330) (lf 90119)) (node (lf 8486322024707362447522) (lf 783718701655769128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140365) (lf 120952655151140) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368641532038) (lf 837761900606865448) (lf 9003074065242245660740) (lf 92368641532038)) (node (lf 62125695639569) (lf 9298023804341949300790) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361361107) (lf 1004410481391730744) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023609) (lf 7305676346494193844244) (lf 2023609) (lf 2023609))) (node (node (lf 936836693155233932) (lf 1008926174237950042) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115288719529) (lf 1008922872280514644) (lf 106115288719529) (lf 106115288719529)) (node (lf 712729) (lf 990906273606893648) (lf 712729) (lf 712729)) (node (lf 2023615) (lf 97859890708516) (lf 2023615) (lf 2023615))) (node (node (lf 12684796045) (lf 963849492611383312) (lf 12684796045) (lf 12684796045)) (node (lf 1614019) (lf 1004423672578670604) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 9002758780282980319240) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 936842186350526506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7305793459875714990136) (lf 1335443)) (node (lf 101716168335497) (lf 92366493548584) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 860288695306485802) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 990868890009862156) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 95668451278894) (lf 1155085) (lf 1155085)) (node (lf 7852204083) (lf 927847081589702720) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045651) (lf 909832140706365500) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 7748434233061047418900) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1008885487810838544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 122604673597448) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1099000919389798492) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 1062947375842476068) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 95662612267032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 801722103908155412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 7231925392399170682888) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 846777889042399280) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 9002947957855609290808) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 819750797209681966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 107758515421232) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 105564055633984) (lf 3154255887) (lf 3154255887)) (node (lf 7852040213) (lf 9298167925027583557696) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206611) (lf 1004417079266902084) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067049149) (lf 7748479269057321205780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 7822203192758487072784) (lf 14429642887) (lf 14429642887)) (node (lf 1548475) (lf 945830694914506760) (lf 1548475) (lf 1548475)) (node (lf 68725987057749) (lf 6124985639985762959368) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326221) (lf 891820483057057828) (lf 3326221) (lf 3326221))) (node (node (lf 2214797329) (lf 954868679756480536) (lf 2214797329) (lf 2214797329)) (node (lf 565257) (lf 1004418175557320724) (lf 565257) (lf 565257)) (node (lf 6778560549) (lf 7305757404690416893960) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 1098986069003108400) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 95668450738200) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 96218744414351) (lf 7822347324439237607470) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034097870) (lf 1004403883919212594) (lf 15034097870) (lf 15034097870)) (node (lf 16980549845) (lf 9003001976861882023948) (lf 16980549845) (lf 16980549845))) (node (node (lf 44533509398537) (lf 10939662412) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 1008926169741606988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151175) (lf 1062958370959122502) (lf 5839151175) (lf 5839151175)) (node (lf 1056863) (lf 9002920916466635718676) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 864770300809052176) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 860285394758287372) (lf 35738222010417) (lf 35738222010417)) (node (lf 1135030266232520916) (lf 828737101985251336) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326245) (lf 828753594659766310) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 1008922871206674456) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 105015977410596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 9002920909869565952008) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 7748461271151486107698) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 7748542335944778924082) (lf 1106053)) (node (lf 1384489) (lf 7822239234749645635624) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 134153237332004) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 828739301008506892) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 1008913530189774888) (lf 8117504252211544850506) (lf 5033271307)) (node (lf 3959873587) (lf 100063074943030) (lf 3959873587) (lf 3959873587)) (node (lf 133605361344659) (lf 909832140437930040) (lf 133605361344659) (lf 133605361344659)) (node (lf 2105529) (lf 828743699055116308) (lf 2105529) (lf 2105529))) (node (node (lf 3422724115) (lf 123158389456992) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897448) (lf 1008923971792142422) (lf 105565532897448) (lf 105565532897448)) (node (lf 794649) (lf 1062972121565462608) (lf 794649) (lf 794649)) (node (lf 8658067569) (lf 114354578391076) (lf 8658067569) (lf 8658067569))) (node (node (lf 846764701211852940) (lf 1134986279256981520) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1613893) (lf 1098983321835044876) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 801715503818473480) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 7231925411090868355114) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3441021) (lf 8117450199120411656248) (lf 872488965)) (node (lf 101166412513416) (lf 7896161319033439420456) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 891806191083634730) (lf 131405532684431) (lf 131405532684431)) (node (lf 1076488969238724782) (lf 7231925394598193938444) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1207006482449645572) (lf 864791194952532022) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3422855189) (lf 1008911876090331200) (lf 3422855189) (lf 3422855189)) (node (lf 64327135158293) (lf 1004418178241675324) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701))) (node (node (lf 5704458261) (lf 6862945479326081286160) (lf 5704458261) (lf 5704458261)) (node (lf 7010609527555859234970) (lf 860288693024784392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8191345281055680184474) (lf 630578717038575624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 891813885987192868) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 95665028186136) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 1004406080929234964) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990891) (lf 8117369107938839773192) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 936849882931986480) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 927831143100301328) (lf 9003002001051137835064) (lf 882786900221427845)) (node (lf 15906349197) (lf 837765195719196718) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434513) (lf 122609103093808) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 8117450174931155845132) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 963877535526600768) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 981897974504865868) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 1062957277017636932) (lf 134704470319253) (lf 134704470319253)) (node (lf 141304224522429) (lf 7305793440084505690132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410069) (lf 9297942718657935556624) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 1098953083654234120) (lf 16980123837) (lf 16980123837)) (node (lf 12839366271999406669900) (lf 6789068426640514777096) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3522833) (lf 1062957271447273508) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 1135012667535654936) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 1098983322371915796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 9002857859474782650376) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 1062960569982206000) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1140924423) (lf 5100560408) (lf 7748542345840383574084) (lf 1140924423)) (node (lf 1071961176664260774) (lf 954858786031042606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329751184) (lf 1004410480989077554) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 801722100888141844) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 113260637323342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 138546787516492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 936859779543466058) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 9002956945263654748180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094669) (lf 963849490866470928) (lf 10403094669) (lf 10403094669)) (node (lf 96718788228421268288176160) (lf 882810539720867852) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778327) (lf 909801896485879816) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 990883183661023270) (lf 3424553) (lf 3424553))) (node (node (lf 30239724216359) (lf 1008923970718318616) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 107758515421220) (lf 59928820162635) (lf 59928820162635)) (node (lf 15436906664) (lf 9003001974662858768392) (lf 15436906664) (lf 15436906664)) (node (lf 3318163) (lf 7231970451485188653106) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8117504239017405317170) (lf 1597573)) (node (lf 31339370061863) (lf 7822284270745919422504) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 860288695038050342) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 936825693676011532) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 8707854109065387671632) (lf 11476770955)) (node (lf 837769598262853778) (lf 864793390553235514) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 1062950674377728056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615675) (lf 1062930883168043028) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 783705503086870544) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 107764958093380) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 1062964968028889170) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 828760191729549348) (lf 8657969217) (lf 8657969217))) (node (node (lf 990895282450497676) (lf 92364077334552) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 116561454579844) (lf 122605478903828) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 891787497708060680) (lf 942183) (lf 942183)) (node (lf 3408193) (lf 9002839863767970807850) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674737348549831868472) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 8265105207707556298792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 990885382885965866) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 7305739392490930634764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1155211) (lf 1008913531129298998) (lf 1155211) (lf 1155211)) (node (lf 4094107669) (lf 7896161332227578953792) (lf 4094107669) (lf 4094107669)) (node (lf 7852433477) (lf 1099000917242314812) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792889672658419804) (lf 7748461254658811691028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558232961156) (lf 7895963147455695224848) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 1004406080123928584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 6936606350433440595976) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 990893079265738788) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 954863182198259736) (lf 1564827) (lf 1564827)) (node (lf 5436399685) (lf 891817739512496148) (lf 5436399685) (lf 5436399685)) (node (lf 1990819) (lf 7231952413996934955016) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 990895278289027120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 7748515319844572790844) (lf 4765048839)) (node (lf 129754989936780) (lf 7896071250339426730030) (lf 129754989936780) (lf 129754989936780)) (node (lf 62128917192781) (lf 122609640030256) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 8117477196528920117260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 105564055928896) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 981901273039798348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1098986069003329604) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127525053) (lf 8117450179329202356244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959644179) (lf 7084387473004291375120) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 860268902083624972) (lf 516155) (lf 516155)) (node (lf 15101305051) (lf 7453151213295266594824) (lf 15101305051) (lf 15101305051)) (node (lf 3359007) (lf 1098987168514752548) (lf 3359007) (lf 3359007))) (node (node (lf 1843361) (lf 119852807847960) (lf 1843361) (lf 1843361)) (node (lf 99740291233316286277107722) (lf 105014769303588) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 7748515291257270468616) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 1062970465587003440) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751668233) (lf 116561319460888) (lf 8117504248913009967172) (lf 2751668233)) (node (lf 35737416622121) (lf 1008901981559586862) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 990896933328093234) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023607) (lf 891794094777729044) (lf 2023607) (lf 2023607))) (node (node (lf 114908697059465) (lf 1008922877850550356) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 8265105228598277226574) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951382) (lf 990902975072010314) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 91262686642212) (lf 2105567) (lf 2105567))) (node (node (lf 14832328845) (lf 1134986279256686608) (lf 14832328845) (lf 14832328845)) (node (lf 1153027620231151800) (lf 909832137485139980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 1098953083654012936) (lf 1827031) (lf 1827031)) (node (lf 3309867) (lf 7231925408891845099558) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 123152819290136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 122608834625572) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 6567707499954620760076) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 7305793456577180106802) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 9003074055346641010738) (lf 1597575)) (node (lf 26940786647049) (lf 927833887450169384) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 1098983323579875366) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 6789149493632830849036) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 963877534318641198) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 102262098198586) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 882808887433527356) (lf 5704933445) (lf 5704933445)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 79169937670160) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 666607518017028104) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1062970465587028060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050817) (lf 909824986230177828) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 92366493253656) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 765693306889125908) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1062924286098276360) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 846774590507466800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 8707773031077955321912) (lf 4630683653)) (node (lf 12550758539) (lf 9298167911833444024360) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 105015708942384) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679251) (lf 8707691942095406694412) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155205) (lf 102265520750650) (lf 1155205) (lf 1155205)) (node (lf 7852204053) (lf 8265105220901695832128) (lf 7852204053) (lf 7852204053)) (node (lf 51132995510293) (lf 909834883244310596) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245805) (lf 7231970434992514236436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838921751) (lf 6715398548333900709904) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 891817738707189768) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294605) (lf 8117197971152999383048) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293449) (lf 909830483788398628) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 864793387331960856) (lf 1826967) (lf 1826967)) (node (lf 5436399625) (lf 936853735786283028) (lf 5436399625) (lf 5436399625)) (node (lf 7315693637) (lf 8117396129536604045320) (lf 7315693637) (lf 7315693637)) (node (lf 3260747) (lf 936856480001851440) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 89619862257680) (lf 7748542341442337062972) (lf 13355786375)) (node (lf 25841409253391) (lf 927837185985052718) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 129755190755376) (lf 6510223377) (lf 6510223377)) (node (lf 16980549875) (lf 8707800028486463782924) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 116559171977292) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 981902372551442508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 936857586962661446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513899808129212) (lf 9002902902068126203924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269899) (lf 864770298393133072) (lf 1269899) (lf 1269899)) (node (lf 1564859) (lf 747674510333100044) (lf 1564859) (lf 1564859)) (node (lf 139103322218709) (lf 747672307484622856) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195173) (lf 1098992666072973348) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 1008919572671741976) (lf 303139) (lf 303139)) (node (lf 129206509461643) (lf 105015306240036) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892519) (lf 7674737322161552801800) (lf 1892519) (lf 1892519)) (node (lf 3277145) (lf 7231952437086679138354) (lf 3277145) (lf 3277145)))) (node (node (node (lf 756683911430455428) (lf 123158389325848) (lf 8707809066472044118084) (lf 756683911430455428)) (node (lf 62126769446959) (lf 864791189114060854) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222074355730) (lf 1099000916571226162) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 747678905225494548) (lf 16577781943) (lf 16577781943))) (node (node (lf 114909770817673) (lf 1008923977362178134) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362543145) (lf 8265105231896812109908) (lf 4362543145) (lf 4362543145)) (node (lf 712789) (lf 1062972121162809418) (lf 712789) (lf 712789)) (node (lf 2056415) (lf 990883183660941348) (lf 2056415) (lf 2056415))) (node (node (lf 14832378005) (lf 7896161305839299887120) (lf 14832378005) (lf 14832378005)) (node (lf 565315) (lf 1004417075508805644) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 6936723444023752441864) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506479) (lf 9002839861568947552294) (lf 3506479) (lf 3506479))) (node (node (lf 127005338443943) (lf 7084333443002902364200) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140421) (lf 115461539381284) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 7305577262904345001996) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 8117450195821876772914) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 8117459203021131530290) (lf 155655)) (node (lf 8486285992611741450374) (lf 9297942731852075089960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 122610311200804) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368641532036) (lf 864783498371137576) (lf 9002947965552190685254) (lf 92368641532036)) (node (lf 62126769446929) (lf 954863182198439990) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361377491) (lf 891817741928415288) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105589) (lf 7748398204264028389396) (lf 2105589) (lf 2105589))) (node (node (lf 936836693155233928) (lf 1008926176385433690) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526455) (lf 1135023662652325972) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 1004423677142073424) (lf 794709) (lf 794709)) (node (lf 1958111) (lf 101158828245028) (lf 1958111) (lf 1958111))) (node (node (lf 14832279693) (lf 8265123208911926280208) (lf 14832279693) (lf 14832279693)) (node (lf 1630403) (lf 1062954524816015372) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 765686706665242632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 1098971775351783466) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3375485) (lf 7453367412465659838520) (lf 1597587)) (node (lf 12416524455) (lf 1134999473396219944) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 882810541734133802) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 1062926485121531916) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 107214061568046) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4094058533) (lf 954868679756578880) (lf 4094058533) (lf 4094058533)) (node (lf 51132995624981) (lf 909830485197799484) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 8707664924895688933396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 79172353589264) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 105012487651336) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 1099008064269221996) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 1098976173398310948) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 954858784151683096) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1004400583371014164) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 7305712368694143107080) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 882806686598234160) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 8117513249515194957880) (lf 10000375941)) (node (lf 12684976269) (lf 7084387489496965791790) (lf 12684976269) (lf 12684976269)) (node (lf 5436465169) (lf 108858027065392) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 107215269232704) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966112276) (lf 1135012667536048192) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510330785941) (lf 945863680263340100) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224719085) (lf 8117414150532183326740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 7895990169053459496976) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 990866691188293640) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 6272559592575707807752) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 963875879145439256) (lf 4362346521) (lf 4362346521)) (node (lf 663561) (lf 990873288258060308) (lf 663561) (lf 663561)) (node (lf 1941733) (lf 7453331357280361742344) (lf 1941733) (lf 1941733)) (node (lf 3408207) (lf 936857579513495600) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 100066497314840) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 131403384971431) (lf 7896161322331974303790) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329751184) (lf 1004406082942500914) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443547861) (lf 9003074034455920082956) (lf 16443547861) (lf 16443547861))) (node (node (lf 82209907356971112272592904) (lf 963883583041880142) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 119854284357708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667591) (lf 1098987168514957382) (lf 7986667591) (lf 7986667591)) (node (lf 1007727) (lf 8117504222524730900500) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 96716463925156082222497824) (lf 860288693293219852) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1826911) (lf 846751500763168776) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 846767993437683750) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 116555749425176) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 103360468844580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 9002947931467330224136) (lf 15503777959) (lf 15503777959)) (node (lf 3178845) (lf 8117396152626348228658) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8117477217419641045042) (lf 1138821)) (node (lf 26940786663461) (lf 7084387486198430908456) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625468941) (lf 134148203995172) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 882782497342259212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 92369916395560) (lf 8707800062571324244042) (lf 5033517067)) (node (lf 102816619585683) (lf 1135007169977614390) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 936853738202202168) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753999134904) (lf 846758097833033748) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5570207763) (lf 1135030264486920288) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 9298167937122211463254) (lf 1531963) (lf 1531963)) (node (lf 1549291054145634328) (lf 1098992666073096272) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067553) (lf 120952453464100) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889287708812) (lf 783718697226534936) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5704884293) (lf 1098955282677751820) (lf 5704884293) (lf 5704884293)) (node (lf 876645) (lf 828737101985349640) (lf 876645) (lf 876645)) (node (lf 3391803) (lf 9002812842170206535722) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 936842187357421610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722499121) (lf 8117369110137863028748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1207006482650996740) (lf 927841589735833654) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7852154917) (lf 105560633081920) (lf 7852154917) (lf 7852154917)) (node (lf 6241820741) (lf 990895278490615868) (lf 6241820741) (lf 6241820741)) (node (lf 68727732019293) (lf 7305739396888977145876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182981044251920580612) (lf 7084306408210998558736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 828737104602660872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 630578717843881992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 909828284765110308) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1135002771930857496) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 882810540257738772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925315) (lf 8707664918298619166728) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 1062950674377408560) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 954852740864573456) (lf 9003074058645175894072) (lf 1105927)) (node (lf 12617859212) (lf 9297996778346138517550) (lf 12617859212) (lf 12617859212)) (node (lf 6510223437) (lf 114362027737136) (lf 6510223437) (lf 6510223437)) (node (lf 16846315731) (lf 8707745985290935238668) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 981891934036115520) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 1008919572671742028) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 1062957271447494724) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664527069) (lf 7453367392674450538516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825410057) (lf 7084369458605781860368) (lf 3825410057) (lf 3825410057)) (node (lf 16980123837) (lf 1098983321566609416) (lf 16980123837) (lf 16980123837)) (node (lf 12839492374438441861204) (lf 6936642379230459625480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3326229) (lf 1098986069003108388) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 113254932774936) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 1099000914557960212) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933)) (node (lf 3162451) (lf 1062963868517138480) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666230281) (lf 10939367448) (lf 8117477227315245695044) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 9298113871936450363438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097808) (lf 891810589130145842) (lf 15034097808) (lf 15034097808)) (node (lf 2023667) (lf 828743699055018004) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849055752) (lf 1135020366734786638) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 7896161339924160348238) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1004417079669555274) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 8707854076080038838292) (lf 2105595) (lf 2105595))) (node (node (lf 12684845205) (lf 981863889644388368) (lf 12684845205) (lf 12684845205)) (node (lf 96718788228421268019740704) (lf 882782499154460684) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778319) (lf 936823494652755976) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 1098969576328527910) (lf 3162411) (lf 3162411))) (node (node (lf 56627600613383) (lf 117655261069336) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535388921869) (lf 122608700391460) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 9003074032256896827400) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 7674692309255023198258) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 9002947954557074407474) (lf 1138823)) (node (lf 26940786663433) (lf 8265006128515753967656) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 882796792805621798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 990868890009763852) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 878307492130979886) (lf 9003002014245277368400) (lf 13624254603)) (node (lf 1089973376620322978) (lf 9298023806540972556346) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 1098983324787834936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 1098959680723877908) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 819734300642705424) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 860264503768612872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 1098993765584724050) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657838145) (lf 846774590507466788) (lf 8657838145) (lf 8657838145))) (node (node (lf 990895282853150860) (lf 954855485616750616) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125357547602052) (lf 860278798225293332) (lf 125357547602052) (lf 125357547602052)) (node (lf 942187) (lf 909801896485978120) (lf 942187) (lf 942187)) (node (lf 3440961) (lf 7674692304856976687146) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 9002902921859335503928) (lf 2483134469)) (node (lf 12550791339) (lf 8265123222106065813544) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 1004423674591936554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323012656) (lf 7453313345080875483148) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731940485) (lf 100066497790006) (lf 9731940485) (lf 9731940485)) (node (lf 7852236857) (lf 8265096213702441074752) (lf 7852236857) (lf 7852236857)) (node (lf 5704818709) (lf 891820491177246788) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792889672658419772) (lf 8117396136133673811988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 8264898028930557345808) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 882810539452432392) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 7231754255613330292744) (lf 53332555817045) (lf 53332555817045)) (node (lf 3383707) (lf 1062950674377408548) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 1008906378532012056) (lf 1826971) (lf 1826971)) (node (lf 581701) (lf 891794096455729172) (lf 581701) (lf 581701)) (node (lf 8929278100447367282850) (lf 7305739390291907379208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457353) (lf 1098981670956531760) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 981874338628845584) (lf 9002893916859104002108) (lf 9597689991)) (node (lf 15839232140) (lf 8265006131814288850990) (lf 15839232140) (lf 15839232140)) (node (lf 53331750395921) (lf 120959097602096) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 8707773006888699510796) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 107215269527616) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1008922871206674508) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 1099000917779185732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513900345131228) (lf 8707745989688981749780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644171) (lf 837748700628860944) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 666609717040283660) (lf 516151) (lf 516151)) (node (lf 139103053766869) (lf 7674512142180183867400) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490079) (lf 1062960569982205988) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 123151745384472) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 93464864047140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958119) (lf 8117450172732132589576) (lf 1958119) (lf 1958119)) (node (lf 3293523) (lf 1098999263142838320) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79790579942186610048679940) (lf 117658683621400) (lf 8707800059272789360708) (lf 79790579942186610048679940)) (node (lf 26941189333009) (lf 9298167915131978907694) (lf 26941189333009) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 990889780932476978) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 936830091722522644) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 116559172206676) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558569) (lf 8265123242996786741326) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 1004423676739420234) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 828753594659684388) (lf 2105535) (lf 2105535))) (node (node (lf 14832607387) (lf 7822347307946563190800) (lf 14832607387) (lf 14832607387)) (node (lf 9445602264933595545760) (lf 909804096918732812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827023) (lf 747672308155727880) (lf 1827023) (lf 1827023)) (node (lf 3326251) (lf 7453286337776762372134) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120682653817520134) (lf 138546787516440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625469003) (lf 111063492804644) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 6789068428839538032652) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 7453367409167124955186) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 7231970454783723536440) (lf 1204363)) (node (lf 31338833158153) (lf 954855485617045544) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 1098969576328912934) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 828739301008605196) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 981880387217866798) (lf 13624369291) (lf 13624369291)) (node (lf 4094107699) (lf 1135009369000869946) (lf 4094107699) (lf 4094107699)) (node (lf 7852433491) (lf 1004410481660166204) (lf 7852433491) (lf 7852433491)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 954842291477086224) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1004384089891045384) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 1062972122370768988) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105569) (lf 936846584397053988) (lf 2105569) (lf 2105569))) (node (node (lf 221199) (lf 1134999473395925016) (lf 221199) (lf 221199)) (node (lf 6912860231) (lf 105013292957716) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 1098953083654111240) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 882803388063301680) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 9002920936257845018680) (lf 4630814725)) (node (lf 15772115115) (lf 1134999473396514856) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 101161445556272) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986896979) (lf 9002839847275296391180) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 927843788759089210) (lf 1171471) (lf 1171471)) (node (lf 4093943829) (lf 963875880890449984) (lf 4093943829) (lf 4093943829)) (node (lf 64327672045589) (lf 1004413780731969604) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245789) (lf 7305757411287486660628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159251) (lf 6862972500923845558288) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 891787499385962504) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605909) (lf 8707493781512778776584) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 936852081955274788) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 102259682131992) (lf 1564815) (lf 1564815)) (node (lf 581641) (lf 936830092729516052) (lf 581641) (lf 581641)) (node (lf 7315693605) (lf 8707691939896383438856) (lf 7315693605) (lf 7315693605)) (node (lf 3293515) (lf 945863679390810160) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 107212048302096) (lf 9002947960054632546364) (lf 11208351879)) (node (lf 61026049810471) (lf 954858784151928878) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 134153237332016) (lf 7583965201) (lf 7583965201)) (node (lf 16443662549) (lf 9002947933666353479692) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175837705) (lf 117660831105100) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 1008923970718318668) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 936857580520210502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9335178535360133824700) (lf 7748542319452104507412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1532059) (lf 7822284257551779889168) (lf 1532059) (lf 1532059)) (node (lf 1564855) (lf 765688908842614796) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 765686706262540296) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1098999263142838308) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 113257214492696) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 122607492284452) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 7305739413381651562546) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 10939662360) (lf 9002956971651933814852) (lf 79174032212100)) (node (lf 62125695688721) (lf 7822284278442500816950) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953392339) (lf 1004406083345154104) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 117658683834454) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543129) (lf 963886876006727764) (lf 4362543129) (lf 4362543129)) (node (lf 5839167513) (lf 1098989367538212938) (lf 5839167513) (lf 5839167513)) (node (lf 2056383) (lf 801734195516096548) (lf 2056383) (lf 2056383))) (node (node (lf 12684894349) (lf 8043735258429244735504) (lf 12684894349) (lf 12684894349)) (node (lf 581699) (lf 945832893937762316) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 7231871349203642138632) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244337) (lf 7674692302657953431590) (lf 3244337) (lf 3244337))) (node (node (lf 100616656707719) (lf 783718699239850024) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 115455096930340) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 7453151215494289850380) (lf 16040943819) (lf 16040943819)) (node (lf 3228003) (lf 8707746006181656166450) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 9002902918560800620594) (lf 155659)) (node (lf 8486322021408760414342) (lf 7084369471799921393704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 129755190755364) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 76969035464716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 963877533915988008) (lf 8707854103567829532742) (lf 1138699)) (node (lf 11216124826914795094032) (lf 981884780365316150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410953375891) (lf 891813887665029176) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248985273) (lf 9002776801278559600660) (lf 17248985273) (lf 17248985273))) (node (node (lf 936836693155217544) (lf 119857707090010) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416639145) (lf 981902374027870294) (lf 12416639145) (lf 12416639145)) (node (lf 6510256153) (lf 1062963874087403600) (lf 6510256153) (lf 6510256153)) (node (lf 1958079) (lf 103358119936036) (lf 1958079) (lf 1958079))) (node (node (lf 14832607381) (lf 981863891120898064) (lf 14832607381) (lf 14832607381)) (node (lf 1663171) (lf 1062926485121916940) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 6789167505832317108232) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506487) (lf 6789203553321033809962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7674728341350577111096) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 8265069178910537269288) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 882798991828877354) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 1098955282677366796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 1135002774548742190) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094058517) (lf 963875879145537600) (lf 4094058517) (lf 4094058517)) (node (lf 64327135158341) (lf 1004413780195098684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677893651) (lf 1134986279256260624) (lf 1677893651) (lf 1677893651)) (node (lf 138001260109979) (lf 74773166424072) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 1099008059235991647) (lf 138003407855771) (lf 138003407855771)) (node (lf 3219847) (lf 846777889042399268) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 963865983540641816) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 860288693830090772) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 7674647250169005228040) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 891813885987192880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 878307490117713936) (lf 9002956965054864048184) (lf 13221601413)) (node (lf 15906349227) (lf 8043618181331607306286) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192783) (lf 111063492804656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 7674728317161321299980) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 927848738507571264) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 954876376337989708) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 990899676537126980) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224653533) (lf 8707709960891962720276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 8264925050528321617936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 1004423672310235144) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 666607514862911496) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457297) (lf 936856480001851428) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 1008911876090232856) (lf 6509830169) (lf 6509830169)) (node (lf 1477224662940811272) (lf 1004423673115541524) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 2007269) (lf 7674692286165279014920) (lf 2007269) (lf 2007269)) (node (lf 3457359) (lf 936859778536783920) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 105564055535640) (lf 9002902928456405270596) (lf 1122313)) (node (lf 131403384971407) (lf 8043735274921919152174) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027440272) (lf 882810542271004722) (lf 14027440272) (lf 14027440272)) (node (lf 1135041812513980628) (lf 747678904554389524) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907429028706310520840) (lf 981897979403911246) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653869361651925142) (lf 123152819290188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1099000917913403462) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007711) (lf 9002947938064399990804) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 927820693310636048) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241712) (lf 828739303625916428) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 794719) (lf 882780298319003656) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 882796790993518630) (lf 3211559) (lf 3211559))) (node (node (lf 10773348921001831055364) (lf 1135023662652096536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 122608163455012) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892521) (lf 9002956938666584981512) (lf 1892521) (lf 1892521)) (node (lf 3244381) (lf 8707691962986127622194) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 9002920932959310135346) (lf 1204357)) (node (lf 31338833174565) (lf 837761897184313384) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 134155384815652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 891789696731217932) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 819750800632234030) (lf 8707854105766852788298) (lf 9597722763)) (node (lf 133603213631667) (lf 954863184077553718) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 936849883938816056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 882786895388868628) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 138549404860528) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1008926170815397978) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 990907373118521426) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 129749620228132) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853200020) (lf 819747494782369816) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97926681115943859833552900) (lf 105013292859412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 846751500763267080) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 7231952432688632627242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 9002893914660080746552) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 954855487496159272) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8191291231262545068174) (lf 945849386612178986) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323242064) (lf 9002812825677532119052) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731940491) (lf 963877534855512118) (lf 9731940491) (lf 9731940491)) (node (lf 7852154901) (lf 1135012667535753280) (lf 7852154901) (lf 7852154901)) (node (lf 7852499029) (lf 1098983325056270396) (lf 7852499029) (lf 7852499029)) (node (lf 68727329366109) (lf 7453313349478921994260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295408787) (lf 756683907336044560) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 1004403881100640264) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 6567671468958578475016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 936849882931986468) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 864791188308672536) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 882786897200971796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 9002812823478508863496) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 1098979471933243440) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 954870333050617872) (lf 7305793462074738245692) (lf 2617319431)) (node (lf 15839232170) (lf 864786791067549742) (lf 15839232170) (lf 15839232170)) (node (lf 7583965261) (lf 114355585286192) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 9002893890470824935436) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 1008911880586788928) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 113257214492748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1062972120760156228) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527037) (lf 7674728321559367811092) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84626873552489231146975240) (lf 819734302119346192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072765) (lf 1098953083654496264) (lf 2072765) (lf 2072765)) (node (lf 123709890978005) (lf 7231790284410349322248) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424537) (lf 909835981346619428) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 116553870311448) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 105014500835364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547845) (lf 7453367386077380771848) (lf 16443547845) (lf 16443547845)) (node (lf 3195219) (lf 1098992666072973360) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1677860873) (lf 5100822552) (lf 8707773037675025088580) (lf 1677860873)) (node (lf 1071961176664227982) (lf 963865985285799982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 909832140035276850) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 846758097832935444) (lf 2023655) (lf 2023655))) (node (node (lf 79724190736521) (lf 963886881576763476) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543159) (lf 8265096221399022469198) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951430) (lf 945866978798223434) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 14832328853) (lf 1008885487811264528) (lf 14832328853) (lf 14832328853)) (node (lf 106115557171361) (lf 1004410478438940684) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843423) (lf 990866690986508296) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 6789203551122010554406) (lf 3195179) (lf 3195179))) (node (node (lf 88858040197222780681601030) (lf 1135024762163740696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 108864469516324) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 666609713080860684) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 8117414167024857743410) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 9002956961756329164850) (lf 1204359)) (node (lf 31338833174537) (lf 864783494948585512) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 945847187588923430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 1062926485121433612) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 95668450983982) (lf 9003074071839315427408) (lf 11476787339)) (node (lf 1089971177395601554) (lf 981886979388571706) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 1099000916973879352) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 837748699420622864) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 630578720997998600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 1099000918718709842) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 882803388063301668) (lf 2105597) (lf 2105597))) (node (node (lf 270363) (lf 963862685005709336) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 1004393986301149204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 936823494652854280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 7674728333653995716650) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 7674755362948341383224) (lf 4630618117)) (node (lf 11745452171) (lf 9298140890235679752232) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 1098971775352168490) (lf 1712209) (lf 1712209)) (node (lf 13577380161132188794928) (lf 7674674273965792755724) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9731940485) (lf 864793393975787578) (lf 9731940485) (lf 9731940485)) (node (lf 3825508373) (lf 954868681635692608) (lf 3825508373) (lf 3825508373)) (node (lf 7852433429) (lf 891820484734795844) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672658288700) (lf 8707691946493453205524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 756683909751963664) (lf 3691192343) (lf 3691192343)) (node (lf 4362575931) (lf 882780300131205128) (lf 4362575931) (lf 4362575931)) (node (lf 53332555817037) (lf 7453115184498247565320) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178761) (lf 1098979471933243428) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 100063074762776) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 1004411578487455764) (lf 4765294601) (lf 4765294601)) (node (lf 1876069) (lf 7453313342881852227592) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 891820483057057840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 1008895936393117712) (lf 7453376421863937851452) (lf 10134560903)) (node (lf 1433647) (lf 864786793483468846) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 120952655151152) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566549) (lf 9002920912068589207564) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706439) (lf 1135014321366990912) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 116555749425228) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 909835989198389318) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107389979) (lf 837748703044780048) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 105012755988492) (lf 516143) (lf 516143)) (node (lf 14832853205) (lf 8707529810309797806088) (lf 14832853205) (lf 14832853205)) (node (lf 3522847) (lf 990906273405468708) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 7516815384) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 12818186276) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023655) (lf 8707745983091911983112) (lf 2023655) (lf 2023655)) (node (lf 3342675) (lf 1099008059235991600) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92918464454791) (lf 117660831105048) (lf 9002947964452679057476) (lf 92918464454791)) (node (lf 62125695688745) (lf 1135002771931398190) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 1004423675128807474) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 1062930883167944724) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697043081) (lf 981902379597906006) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558553) (lf 1008919573745631310) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1062960575552520266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 882796790993436708) (lf 2056439) (lf 2056439))) (node (node (lf 10805747853) (lf 8265069165716397735952) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231151776) (lf 1004413776973873164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 6567788562548890320904) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 9002812839971183280166) (lf 3359023) (lf 3359023))) (node (node (lf 100617059377319) (lf 6715398561528040243240) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688525) (lf 111057050353700) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 6936642381429482881036) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 7674728338052042227762) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 7674692312553558081592) (lf 1335435)) (node (lf 31339370061833) (lf 981877083783921704) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 105014769352746) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 882782497342357516) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 1008901984982138926) (lf 13624500363) (lf 13624500363)) (node (lf 3825623077) (lf 954865383100809274) (lf 3825623077) (lf 3825623077)) (node (lf 5704933397) (lf 891816086688284732) (lf 5704933397) (lf 5704933397)) (node (lf 16846315739) (lf 7453286327881157722132) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 963849490866044944) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 105012487553032) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1098999268176199772) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105537) (lf 945853783786012708) (lf 2105537) (lf 2105537))) (node (node (lf 188431) (lf 837765192095219736) (lf 188431) (lf 188431)) (node (lf 56630151012359) (lf 81370236190740) (lf 56630151012359) (lf 56630151012359)) (node (lf 1876163) (lf 6789203534629336137736) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 936846584397054000) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 878297594512916496) (lf 8117504242315940200504) (lf 9463472261)) (node (lf 15771984011) (lf 7084369475098456277038) (lf 15771984011) (lf 15771984011)) (node (lf 44535523155985) (lf 103360468844592) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 7305757406889440149516) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 1008908582051905594) (lf 1140973579) (lf 1140973579)) (node (lf 7852236837) (lf 9298140903429819285568) (lf 7852236837) (lf 7852236837)) (node (lf 64327135043605) (lf 936856487451033668) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067180253) (lf 7453331363877431509012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 7084333429808762830864) (lf 14429642899) (lf 14429642899)) (node (lf 12953559227) (lf 909801897895477256) (lf 12953559227) (lf 12953559227)) (node (lf 68725718605901) (lf 9002641686692668473352) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 990895278289027108) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 1135009369000722456) (lf 1826959) (lf 1826959)) (node (lf 663621) (lf 945860935041040404) (lf 663621) (lf 663621)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549)) (node (lf 3342667) (lf 990899676335603760) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 1134996725959720976) (lf 9003002003250161090620) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1008901980485681198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 134148203995184) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 9002956940865608237068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 123156241842252) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 117655261069388) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 990900776048754758) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872510601273245884) (lf 8117477200926966628372) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1794203) (lf 7896071233846752313360) (lf 1794203) (lf 1794203)) (node (lf 1564847) (lf 105012756086796) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 74770012209160) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 1099008059235991588) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 1135020364117164056) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 105015708942372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 9002902895471056437256) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7453313365971596410930) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756683911430455428) (lf 138551552344088) (lf 8707854102468317904964) (lf 756683911430455428)) (node (lf 35737416572945) (lf 8265006136212335362102) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605092925651) (lf 882810542673657912) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023669) (lf 9002758786880050085908) (lf 2023669) (lf 2023669))) (node (node (lf 7674566190327676371080) (lf 117660831318102) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 8265123246295321624660) (lf 3825541145) (lf 3825541145)) (node (lf 794711) (lf 945870277333106768) (lf 794711) (lf 794711)) (node (lf 2023663) (lf 828755793682972708) (lf 2023663) (lf 2023663))) (node (node (lf 14832377997) (lf 954842293356625936) (lf 14832377997) (lf 14832377997)) (node (lf 614467) (lf 990896930777956364) (lf 614467) (lf 614467)) (node (lf 123709890896033) (lf 7674593206973476683784) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 7674728331454972461094) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 7822203205952626606120) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 122609640030244) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 7674512144379207122956) (lf 16040943787) (lf 16040943787)) (node (lf 3260771) (lf 9002893911361545863218) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p29063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf861c383e087c70e1c1f144938712124a277c57309dd13c62b984f086e70d641b9437586b20dd22c2c56f0b0914c62b885308a5b15c4296452b8ae214aa297c5710a5d429e1c390a68b0715bc2c145818ade16022c3c56f0b0d0ec61c283b0a2db0e248b6434d83a20d3286bc57321ad43be0f290eea1bf0d7486f518f808e42fa865c1e121950e5e02483968e9f207c3a7518d84d20354066807a8ed7207c3b54785903e1e128c5c15d031546262e68398810b059c04243b180ca17941d8518781aa034401351858ab616128c1c49d096e12cc76851818d36156436c44918712124283cc4ab20f111c60ab869508e214628bfc69d0659395e1f8840b1cad45f676b849f20f94266777908109524262248c651092145ee1c4838309b545e60ad80b3031512460908490a2ef0e1c30285b4865f0d6c19751758be202242cb823110061dd63c78774a2e7045c2495171a2d645be02c8206a2db15c42b9848ca2d7178c2ef8708a2d308d419651678712045c24851658d3a0cba8b1c38909211cee3f5873a840707842ed8202a2c3030c130433186b60cc28afc35b0d3a0cc28aec55f08d9456e0e780b9020509be1af826e86e30d640e88370a2b309ac8abc6270c4616d28aac1df011208ca1bcc72106f1454e8a991551c960fc47305155a2a645541f78e4ca2ab0fd48a9ce551ca6101c722515188060ffc1f6906ca1d317c40ef808921d208cc3b6873ca29f1c2c35b50c386fe17cc8619148a29b0fdc1f9907ea29700dc8a3514983be023411951478b760e3a3d2c7eb0f491d363c7874ca28b101c2048d3c8d53166c2ce86a88e6b179439a51438b8a176c34c44318ade11840678430a2830d6439081d906e944fe40988110c6944f639081d906ed44ee30e835704fa030c12f480f8e161a44306853f0d7218cc4138829101d44e60668102869b0d3489bc71b06ed44d63878368a267159c388845f0af544c60ea83768dbf02cc36f805d004d43a604490e8a25f1a6438b87088b131c842c4512d829a0524755512b8d061a2c3845129811a08c2083c23704720f8a080c10703520402893c277050224fa2c4c56f03b21622892c0cf01fd448e89185c10b7a420a891cf4b0b723d3277bc21b042a3bda7b3cf0904223d9a890d12120ea16fc84b51218b7216ec83b511f8b6a196c30b511d82421252168c35505a1446e27c8501139d446604a83dea22f15cc85c802702b207023bbc8330eed44560a48e7b9cd2084473d46998d321a5c2da51139e163da41088d96840b07841025111812a0f8239ac1e10e69443e7e683f11f8d442e1ac871f060a0de272dce5b20ea442c8344e5ba21e0fcc1f88e5aa21f42342058e50a21b0d641bc510b87f20fc472351098c3a09dc31a50ad8aea03648565107812a0f8a882c69f090614b2881c559069e1b72880c7170e121a5c30085b4a1ff43fc83a84091cb543fe203840d1c8d43f672c9093081641ca87cc567039a43e42bd90fb8f321fd63fb87f4a1f307341b650f78d2a055c18b50f58ade15742c250f38ae20d6c3538708872b01241ca50f18cc61b62877c65102420a5a0cac6410cde16d20c9c193034a06523adc30105f229ea39cc75b10461ce2876c8070eb943ae357840d0c2143a6015840501be029a873c5ef0c1d43962f8860ea1c71844870c7a1100f207440350df8cfa051417347b78f6e20843cf50dd802a003403e50db804200341ca50d98b7e00ec25f838ea1af19f40a284f2a1ab1edc410873ca1a719fc3428708a1a3011c1ca50cf8352069c13786ff05d1021634d852c810702140058082a19b15bc2c450c9870e4322865c5db044a0b6c0308206a193181404f83e0a18f16d431586430e11044e0898111038143161c185cd072942b63148430a13f0e0c20d83950b360f82136c35f04d91b7e0b5817701660704088909e8dbb1b7437686dea13f0784013816b02ee427a3e9c1e521591ec62ba84308ed31da43d5c7eb0f611ea641087b68e4b1c943d4439787060e5a3b6c8210ed91cae39587d28e4f1c9c3d550c387a21cbe3978772a18318443db882110091d9e4118766872f173c1cb50bf870617241ca439789a60e5a134c35f04d11ef61c183948e5f1cbc3de50bd8ece208c3b7476590421d923b8c81d0ee142ee0e3856708aa01b42bd80ed0e8f1fcc4098746a17304fc0a18026a16f050409e802686ef0d641bb50b58d36057c29647dd818609e4075473580ca081a1b5c35106d51cce30e84530e2215a406181cb0af61fb43f987350e661f743a388110a3603a41fc8632a167045414b50b180ee01e401350af893212b481450ad822a191c14b50a9a15240ac1f99038a1530fdc2049024a14f056c0af83e2a14b429481d840b204942961fc83f32059079e0ed81e690bb429c852885d1e820a7c7f850a7a1520ad414e82b11e49229685382b505623c4242ec2a305723c5241fc83f11aa211c13e8894907f20fc452827910b942ae78382ad1f35429685290a9a1520aa415f8f12a1533cdc1528fe8927b09ec142893ca14f3c1415f8faea14b3c9c7ec82ad204125de4bb90a3889e11642218acc92ef25dc573845b12e125de2268451087225da41fc27b050a20fa850c05d213f01840e04def808e0e62016c02d213e00ac0178deea13f00b46a080351a5100b60168033007234aa84ec1cd06d1) (ReplayFast.packedGroup 6 0x48ee0a284f48f1315ac1a9866b05160b44375c7890dd546ce38691b2a473461c13752378dee14b291ac389070e14aa3e5c0d904dd1d4e3a987caa4671c842c3523183621ec2917c303221a48b637786f1244948ae11b826ca45307a4116826aa44f06c4297522383ee09ac13486ff244548960fb826f244706dc17451e5867e4792910c23522d303648b4521f8e861e9a90ec6fd0db5486e3529219847a0cc290bc0412252009a90ac1b10209484e2f083aea423134c1cc520f82be154c0c85195839a4652906c1150265443e8878fba8fdf1f7c3f7520b818a03a2904c61b018a449a8d6c719235947968f2823506ee06940d491e0a40f1be48de51998e324662902c15902b642c28afc23522bd02d605a9116a40705640ad8026a26f075489b520182be06428ffc071229547f60ae915ea3f70564097818ea3f31d0c40551f79c46387c1f78e20a3eb0fcc7e051f38cea1c228f8c3cb0c3e10528f7c64b0e11478e0ae91e2a3db016c03e4fc99f9210241fb8fb89f933efc1f98fc8a3d71a9419851e98186187489351e7818609e407451e5846a1bb43788331036246f2884c7f3102244228f1c23523c346f437c8330a3bf173c1cc51dd8e1e476e1b586b923b320343c947b58f6a1fca8ebc0cf22b5475603780ea8c6f02f40ce8636a2871c448a19132808f011c1c951d38ec61e9a3a2c7770e89474634a83cb0a3502de03c80b70201473e85b82e8a39b031c20b51cb886e16028e4c6a70a61471e05b80b1004d471622f82852329464e30d9192a38709e406191c186d6467407451bf819604128dec23504d946ee8c28632a373055c34a8318a36f090c12851b5819a456a8d9d1430af546c62ed8204a35f17341c851ad83a6157c2c351ab83a643328d4c15f0a5d469e30d8414a34b17941d751a3836203fa8d0c6910a351b860b486a70a5d18de18c822d04d918c631b86e10c61467e389836aa33b1d243cc519b819a09b28ccc55f22e1465e38a836aa32b1c541b590fba1f615ea8c9c0c5082946163cd8816a2fb075c2c2517583ae43328b8c1d30b091fd62bd87f5102945a6314826c84c3187c13051618bb645ba8accd91096636728a6c5c90721452e075874b0c69451e39587a2a2871ae440687ee86f30d641bc47578eea1d5a89ac1d1221944a602a8057038120060d18800a24f03a4319874b8e96205a88fc0c501d5440678485bf1e2143fe0688268a1fb048432882988dbf011436f50f9870e4402878c1df22e943ae2e5911e8e6714dc39950cf86be4562861c1e122e13d9e8c1917c9def3bdc7b3509d8b7243aa41bc35121f120d687f90fc906715bc8c244718ad211c2418c3f9229920a6205914a904f0234861482386ae4582410c35f22d1207e1419126903b07848a1481986a244d2409c37b228d1fde2f99128820f0e1c08347eb8356433a3f1c71721e10db61a8836c84bf0d5c12f422f83be08ba119c1df046508c60ef823087ab0dfc1ea47dd83921f722bdc5670af50b4e1aa82d283eb07740fa41f183ba07c20f9c1dd03e507be0ee81ee84c30d5c13043d186fe0f42167c355059d0c561a983148f3b0d4484e436986a20da21b3c35106cd0d961a88364871f0dec1c74477870211da1d1c37d074511ce1c0847288f70e0423d4475870211d228dc5690a3510562b684148ea71e743a9479b8f3a1e6a3c4c79d0f111d2e3ce874a83471fdc0d147c98fee1f223c7c7f70fc51d263fb87488ea31fdc3a840098f1e00223b1c78f0ec51d0e3c787428e5b1fac39647418fd61d023eac7eb0fa9204640988108f8f204c3e347b590261ed23bfc81f0efd203641488268fbf20a43ef47c190521f023c6c8290f191ffe41987fe8e6320cc39847c390661f0a3c5c8330f151e0641987809007203440c47e9901a1fa23edc80d0fb51f9e40e87e68f7320743dc477d903a1df239fc81d0e7d1f6641187d88ff720843fd472390421c8a3e6c8210f991bae41b86ea900320d437547ff90621baa2cbc7ff0b2d1ff63fe85968ff71fec2cb47579006165a3aac8010b2d068e3aa81a28ea71d5c0d147318ea6068a004c73100111cb639680088e531ca400447238e4600228c8c049099e0e6218bc353062d0c661a983188a3315a428c44198ada106220bc56d082d0f3e1bf83ce87a70dfc1e943cd86fe0f3223cc38108f146261c19188810b15c4042517f86b645fa1bcc1d906f145be0f0916e9bdf0e0c6f7517783c645da8b2c35b22c945ce1c49172a267072c89951498be6452289cc1d5227144661c39118a23b194488e5107870e441a86cc37b21b143d60e990f4a1ef0d4c87b5111870e44421cac383072943461c190d0a20b15c488250b58ab242d2135c35f04d509c61af8270886b15d421a45298ae214a21c9c38307250e661c1839887230e0c1c843e5870e0f921efc38707bd0f761c383dca1670794859442f8aea10ba216c575085910ce2ba843285cb0d7417242e986ba0ba2175c35d05d512361c4848c86670d6c199432d86b60cb2195c35b0655081e0f0820684130784104429383ca0a4a14bc1e5052d12561c48494891f0e24247420183c208021d7c385075d13de2b984f689eb15cc27a44f38ae613ca171c35d05c50b9e1ae82e68537079414d429583ca0a5214cc1e50531090e0f18242875b0e141d643a9870a0ea21d5c3850755)) (q (ReplayFast.packedGroup 6 0x158a98cc563262b057c298531386360a62968d0d7052d441e04585ef220d4ae614c830d063630446a252af85aa081a939c3af1bbd441e1fc83d0a18319f49394d258b36166420d83ad195f00541f04c95811617bc1fc90c107a1318601a802f1a69302e5b1829f0d122d92603c5c3007a079a5fdc20d03cd2fd628e917297c70b245b24bd38496332a5d0c81b0cb22e825d3c3f117092e865e98ba717420b0c63c4bd3974e0ab41558bca974f2f4c5d38ba0977f043c5df4ba7853e1a245d34bd385560adc3448c60977f18fc23c4b3187862cc25d6c6cd0b96199a5ccc2a516c52e3e32c8b19854a319a520c5cb255d206e32c881b14822f7c5ed8be305521a246054a418cb22fa45ed8b571482060c5c74a4196ae2c645cc87731676092c1228c0717a62f5c2f88259045e2cec1228bd317ae09641258c0706ba0d7c0c48c01080e0a2c5204b9980762d5c3d28189049630046038b53880e204a58cc4ad0312300240dcbdb16ae206c5c7829d03062f8a40dc2a117b5196658c8b5316ae4ae45fd8be906b60d74149923d052a04245c786390b56191c6058b990312092c32c8c010d5e301a32cc4a90496301c5d6881b0cb12eb625487d50f4a11e486c850f07e2441c5fa4b9998162e3c1608be297171d940f94b5396322d4c2df8be896a72c641ad835d2566302a58cc2891632170c2e092f496334c5c5d68b1917322e2c5d6931716322e641618b5297332e645df82c3057a4b74657824b03124c4c6924bbf858600f459d84b5071e1e9c3b192dd03ce083462e4bbba5d6093a5ccc35b06ba0a5495c8bbf25ba2f2c2538b3b06be0d642d593151732136c5ce825914a2250c1428a6a96334c5c58c82ed17764b749688bca97770adc58ccbad262e4c6458c8b5305862e2e96e8b8a96332c645dd82c325ba0f0c5a64bbb96320d6c1ae80f717760b0c9598c9497774ae496e81b90dea06ac381822909e6136c86684b5145628b4280899496330f0c58c80f7077e2eea98dc01d05254c6659d820d04160d741ac830b18752eb698b8289175a0b0c97a531786b60d7491e531586b60d7c9795313880e347a988cb3b03d208aa876c5ab052942762f8909c962b43b43074031962a00c40158b6a962b2cd401b8b14a61f09f4307530b84fa0a144d052d78c8a458a968c2b905862e9a5cac4d302652cee5ca92d716760d741af8203044e4b44985530d8b56090a985ccb5077a2cd2984c14d00e94c1e044808b184a4bac65c4b3b86ba0d7c101822725a20f0c1da8b3aa60b095412685fb04854c0e36992b48eaf17cc3ab9148a6031db411952ff8b46185a97ec28504fa294297dc5f92221200e4018658a5f3191408b84cb22c54bde005801702654bd61ad835d19a24acc63352f38126090a978c189049d4bbe04480a6a5db0fc487352eb86b60d7c974c605013e090a96bc5c925ad4b9e2f983d0a5cb0a1413e8a4ea5c7256c4a0827b12e14b862d183e0a5bf002c3de52d7972a4b5c3de52dd86b60d7495952db8e561eba399c1570d2a1cca39cc73903cd4b662b680c703454b5e1ae835f00164b562ed8208a5a7104406d8466a5a30d741af92cf8bca019410452cd8bf2441a965c5c907294b263ac87610eba1ea43a0880707a2029c225860ea58f17248c852c581161d843a080aaa587106c86452c180b60eba95fc08d0be60f4a95ec08b01554aee2e784cd1bdd4ae61ad835d256f0484328829aa56b17e430b4bcf8b924a925cacb95179d4ace3238294983702240554c13803a04ca608c5f122a92e565ca8c11053e0ab4609868918351cfe39f875ca563125c8a652af8c8a1b3433352ad8bb20eba955c4cb2553045c09952a78dea1c0c3464b9586b60d7414a923d0c8e2e541618c1aa54b010c3de52a38c8a45ca950c35d06b20c2a925c35d06be016410048198c3a492a3c0c33d10310d4e1a986930ffd0b4619c813b0cd60a2c17782d110321e043c851c18e26072414291c0a3a7474c0f344898b4a0eb4244529f83c607841354489891213da8f7c64f23dd4a76758904305863cba915c027230e48aa399c27d0e654a6e2e790d0a53309b4137823903f616d294bc61d08ba09f431a52958bf6185a949c1af0a614a460ce851aa51f05a4353852ca51b1c5c331868ca5171c7434652898192032c01352878aba4a1638e9170a50746741b6523383b248ca940c67b05d549fe23390cca4fb0d241bb520b8396112490542d38cd604ec169527b83aa49de1849276a4f318344c952778e3e443293ad0b909e949ce0a284f6a4e31a448d9506da2a620c4836840b211d49be08f811b038149b623e84eea4d71a4429e914ea4cf0714933526983a615742c15267867a1c3c17e8368a3b71c3c348853f23b549961ad815d0381498e0ae8330a4c318a406c8432a4bf05e4089525da47a217292dc31906d61e343c951fd868e47f28cbc1cd232d45960ae9164a4b31d1c074515f82ba457a083c62922d20364137810703f207ec1d78434a4131c440e59208a4af03540ff826ea4ab11f42795247a48e058c14947cb8c521f2a929d16908cd494613481b705d5491e877924705291c863908584a49f0d2489e524d8d221ae2925c27d0c6549261568d9ca48f193c2965245808201f2921c13d05c549063e387f2a47f0564097818ca1ef0a2c87b478982761e2291ec1150525) (ReplayFast.packedGroup 6 0x496613e80c308be496489948378e2a20da390c1d90e414cb61f58413159d4ca616182af17b94c4e02c807c944f10f451351a58ae615d48d252df80160e6295cc56f0aea1192514ca39088228a2957d2af053e0ac463252af98fa0a9463152738b9a43423aac4c30ea943c612c90f0a43f1d0c97751f781460942661c463198547662318ceca3a70e3c90f80aa891f131424751a597a20ec45f951a38ae615d496f83aa8ea71b4433345158ea61052289c5150a2620028c4c059010145b60249188a2ab30641d88ce0a2931d5424d8d10a27f191c88ec11505313f2632393129bd703dc23247298e521ee488345978ae615d42cb4de38b9a46426c4c3f3071d0f962b88575013e18141f24d838c8e0a626b5c43b088e275a4eec9cd08a627725dfc285177d35762b985710e99354e01e91d3071d3546204838e9a8b15cc2b88adb0a722b826a1d0d101f92efe389861b0392112c5a5c7d506d91ff638983668fab44fc3cb4771a3b21ada3abc25903e5123e2b98571091d1d56322916c891f045c247474d8712447231ec5710aea17462fc83dc8b2f016c1d545178d4e05a419843d39f9247da1cfc065234907b60d291a2825b07b4021804907a64534096800d08de13641cf8d6b0aae0f8a1cfc0430092350415d8d63058235942c7810d0c7600a4007800b0702022c28b87d70fa21cac3ba87b90ba235c42dc85ef220e0e7c0ee81df1ab6357416a933105250e7e2088009073e165a2e8c2471aba077c8a487f71abe0c3412c829305aa356a28bc04300923504086863b092e145a1cfc5d1073e4cca28bc4770a2e138c2ec8d6883db0f4c16181ec873b014c0f941ed87a6010c024858f07a6010c02481ed0572352a0f6c04900860e741e985c10c76453424b8029001e002c0f681e70eb21f3423b84e109c64ab46a841ed841618f495781ec8c7b169414b82d503db07b46a1439d87a6010c02480290016043c0868d49073a1d642e082b91a96079c1058d47041a350c23cc5db255d0e760068049008604b4086810f1a920f4c2e081db0c764534007800b07021db43d487cd057e353423c8d572572169431e83e31aa617bc88387fb08220eb41ce8d508c7b18ec24b80430092002c287847309c20ebc9964479821a012402183d3229a04b415f8d4d08de0e8436984d88743172430b412d87a6010c0248029001e17b42d5812d021e04346a48d4107421d643b682bf05323534186831b22aa35121d0c5c10b560ae414b8d4b05aa350c0f381ed841a351a096d14d07a611e42d585ed0c76125c02180490052003c0058381025a35046a981db0b82022c1d087590b1e0afc15c8299052e35346a5830d06360b546a28d4322aa079c3ab877303da1cb21d0c5a30bda0e043e687fb0e4611dc27083a1265d04b68a683d3055e0b0c021863d0b4618ec0148d710a2e1f5c3a685f50bee2c7c5918497025a052c8958d628a2f125c021800b0a2e11da31ec63d058216ac021800f058635746b093131ac918f604481df005216e42d585ed0c76125c021800f00160b0c6b087550c7911e6005800f00520124021849708f1145e27084e30a2d1d562d185ed07021dcc3b887d50e5a1ff423b84e10742145a23cc4790b1f163c15682af1a81163e6a482c31ac111e630285f90b56168c31d838105320a5c186835b08f235046b88d5d021a0aec0ef80891822358c3b982d50faa1cb46ad847700a6138428bc3af1ad111e630085fd05860ae458e912b1a950f4e2e48043009200a40078d591ae62d445a6858f1bda16f415e8dcb07a61d640f382ab056e082c6d785171b7d0f4e02180491ab204346b9914d092e163c6f682bd1b960f4c6f1800f001a1db43e682ab1b5e1d541f1850f08f218e499a47558b56181414c8d89061a30422c7c04307a6378c6b980491ab204348a68497001e00342fc83e30a1e163c3b687cd08f22efc2ca86391b5e0af46e582471b1218f68aa830d0531163e8a6800d00860f4c6f185f907c6143c6b980491ab204345a68b51092e1724014800f0eb20aac15e82b71b5e372c6df82470eaa36242c6858f08f21f5c3ba9155061a0a4c183851687a7010c1e98ded1ae601246ac8b4d16a2172415e82b71b9636fc31e83f71bd61b4c405c6170bee17d4895463d808635cc0248d590116076c086914d092e1724014800f00164b143aa858d0b1e18f4405873c8c7b002c0078029008617248a680491ab235cc0ed92c50eaa163c2c6808b021a125c1c080a716961efc3dd80090e5618f423b84e109c649ca5a5c0db01160f44208846726523792405c3810f521f3439183d108ee18f420884e3075a377a1e9c043009235646b985c90052003c2de82bd07a6202c1fc875925921ea49698de4901716f43aac2bd056e36fc1558daf1b962d345a881e70416145a31ec5db0bb2360c0298dde8a2f17ac2d285d505320c7c89543d387f217bc2de808b03b62d2c5a783810e7a1d0c3a087a910161d8488383d30c1e18440f385110a2e1c2c30d914f041617ac41285d10ffe18f43aa52c9811617bc964533585320c3418d9334a66f17641d6533598223622999c3ad1ad14cc618d82af1ac14cbe1d78d50a5b74b6c239532d89c63542995c69b0a514ca60708d9ca64f169410353258bf20f82991c60507c54c861a78254a5a7441c969931f81160fe4053531d82be))) (q (q (ReplayFast.packedGroup 6 0x1034204906ea86f154c8b8543586762a42a19c1e30499430687e90c083eb014c0fa5431a5d20942a0ec33d283950be0d38584a827156c36c4951a8262542a16c553235150ae049824ea8530a1413e8457149d509615e8ee6a5fb4bf4a128ab6a84f296413c8a76a84b09e4535542392ba25fc13d8942a84317d430b541f9d523f641558f26a817502c4b2541d86762a4aa0bc6150b69504ea0b828528255036a06896281cb03942bd541b8242124a36ac5510da942166df83b7205d37969bb82b920ee42141db8de4a82f505c5404a59958a09f452c541988be1154556539980a64e62a08c03f00f925464a6941112a1505e13e8a3ea4831c34920541590b609ec422541384f2290aa08c27b1275503e53082791559502e4a5827b1315294e527860d14b125165299411128929be537940a94a7294c13e827915795036229895a94df5034142940e94a7294c1428a6ea817502c4c4541192be09ec4c1540d958209e4539530ba81a4c2c48c827b1225503e13e8a54a81b272449282791355502e4a3827b12c1502608b84d4a80f44340d382e8a75b1be437f93aca80b1b4c2c354038da645f2a00d1370c2d4ffe2e58616a7fb075c067846102054fee3898368a7f3026c9f653f7a02a0a947ad53f59e7a3fb4156905c859f04dc16753f387e63b52791c60d236539de73b82af1e454fc632382969d4b033c2174827861e209a329c2ad1d49122e2458652a7df1be4122832f27db17fc12153eb839e02e407e53e9a2fa118a9f3c5dd07514dce0d39372a7bb16649ee53e58bfe093a93ad3b324e94f060d393c0a7c7094412a834304854f5632393d4a7c3078c12853df8c5617fc12853dd8b3618aa8b5c7070df21c14378916aa7b717f41f053d9819e118a048c091011e07029ebc11d063a0a4a90ac05f075945ae8b58208834b069490a53d5a45e136a9e9c1b106654efe0d393bea7a304d417553cf80ae051a9e6c081007e040a241c557090549460f181e103ca494277cc6cf0ccd35fe6bf821b1df14de62ee9378a79717542f553c980320eb29e3c1e104554f162428652a78716942d5862aa78306dc08253bf836e040a9dec1e103ca0b929ddd0fd21ad4cc63129330a773076493b448389064d429dbc1f7060e4e5223fc47f276b13cc277814307594ece1c4838509dd48be0f283890ca216d2181c303245e07dc3f553b1807e02029d7c1e303c23d129d6c531035e13da18ac693062943ee38a81c50a8a43ec93345598ab246a23f8c7f10fda1e143c582cf04b20c529d5c14505d54cf699e8f5b1cea0abc78e53858b1e4e12375c3550cd61bac16953a9834a14b29d3c1cf10ed4cee38a90fb0f393d4e99d8f52a74b140457e53a3807a0e3a9d0c113028d0c8e38387050dfe0bac19181c0a73f11848ba539d823a07029cdd0a51c7638c41f88e349bb70ed46ed53998ba60e8a9cbc3f110254e560a282e897172e2c3ac5393802e01f2072c74701c90e762e9839ca70703f49c18100a72300d439f92eea0cb00d4000873f8e7e079a6eed0651bba0ed46eb506587860ef4832458f8b1e35641558dae807300e40f3538f886e43329c6c3ad01aa09a29b8c0cd26e13d5603082069ab7171c346421f843e084c6ad4f539ea639cc1578f189e9743f41754e179e96385c1f98f54a6cf4d9c7a583ff1c2d4e2e9c583c5077e359a9c5cf47078635b29c4ca390a16266a9c3c06504094e162c78d72a6ef35b49bb8f46a707075c2315381801a005404050bd80b2015c17541f3a17a07ca9bfc62908cd4df61da8f50a6f74dec6b383b51ad14dee1de83c31e854de6210806507594dde1db8f50a6eb0ed47955373836e03f29b8c0cf0c554dbe0ea910ca6db07dc17440ad883a4322054c741263d0006056800101514dae02d9336a6d315742354f45819a09a2708c2650c5538367088f4507f23832708c40b07e238429b3c3fd080a38329b2c1a5036203f29b1d08321220fcc7325361839e062a9afc41d22214d1e02d83aca593073c07e46df83c21b7a39cc02f0e711f5622e87d4a5330fac964522ba53e48aa938d157253147a613e91e898171964605524b8a7249c2904c44b2411470e0e491c2a187492c861533f8baa4d1a92cc1cb24b14b6601a81e69b1300dc6c44d51806e3542907c35725b147c606391f0a3c70d0c8f151d182ae47428f3c1c923cd47160e591c49483130c520414182824cfa630c03d18c1457e1a2915e9067074c90748298e3220ca1bdc37b10511fde0ef87f68f3b1c543ce52a389964a8a85ac57121694d760d281b102054d6e04485f104614d6628e83e2a47719f491d53578baa175c384527d83a249f29a9c55726a5145e1a182350a2d4d56049808f04d949062bd9241082d4d4e23e935182be14b29a7c1d30b054d3615b82bb1ae54d2e03183aaa69306bc0d3818c8913005c09f8488a68f17d42e285b4a68b17741d6534380be07029a0d34108b611642268970a6834d044c4844f12dd4d0622e845115cd4cfe0fe82e8a67b4cf415582c320294cf677382ad1d414cee99d82ad05563b6a99dce9d0586401a99cd067055a3fca39cc2110e7201d299acb3b042208345925333a3de0a6243bc575019e070243ac87510ee16d284ac7e70fa13d5e14582c48fab186c3ea4ee59dca3d5c1619094a26f0d2c89b53318c4216d2997c6f90f61) (ReplayFast.packedGroup 6 0x2616067898508a22b8a913c1b709ed10be216842f0df2489a918c5290a561be491851c982d24722a80c85708a2237aa7fd3ad085953f634f86a30b6953ee0678432a9f301241cc54f78ad6159c56e844f161553d6228897aa9e72b8c2278b0ea9e31bfc21284f6a9df175c33a85b4a9db12bc66354eb8fd2152aa74c4b71789539e2fc85b4811b15b42b4808d0be60f52a72c257259d2c4e2e48b12a9c7109c90a54df8aa64d3a589cb1329a1537615f8c9a992b195c64a43cf8ada15a41e75173898a45caa6dc4c517e94a662b4856729b943962b4856b0c7611ca589c5c5077e3334589840508022db4663818503122ebc1608c9a96270efc58983b9196d42562b4856b0c76128c872909508e543962b485670d5e128c2a44b13877e2fac58982c3175d2c4e1df8b13198a43941e28b36a1cb17146668beb00b643945b6805b0bd24ec2872c63b0ad215aca6d87590f9a12742394b138b8a0efc6668beb162616842cf85b70b321594a1183c5166e016ca6f8baf0082045c013808729c62db401a94db25321d843ae8cbb0e82201c04f80a7184e117487254db8082536ca3d54e3812203d4a0854e18126009aa6fc3bf228f0b0c5f544a78ad215ac253863b228e204aa6ec6af0a91451e8a38472879b15b42b485ef0799536e1058080879f022c1e754d1a9a20efc66954d1979e5342a6cc5690ad6043423a54d7879e1ea43f254d5822e009aa69c5cd072953461e28b4e8e371c6c1b94bfb8b862feaa67c7110af54cee0e6933aa99b196c3309330a9970d743398708940709fc3898a02a647027c99154c989d621daa62c0652991428685082089c5b531416182ad1d35385670a82ad1c5953262f283aca98f19e427a54bfa97e4e12a62ce71055e3c5aa61d1ef052953061da8d92a97f0ef47a94eed9dda3b541f78ee0a97b19343248708a9774c9486494b981a209b2a5bc4c1235d52d62ed8206a967190c3208708a9630d2c89e54af825e04c48c34261818e0982a56c66f0cda16d2a0bc613282d4a0e0e492829e9719f47a554ab8ab6160298fd31f21aa441aa54c1c900da09fc941d28301d5529e1429448a94b1c7c9b754a3839e4d84369818ca9430104040542389d6018c1d74a178ce213d2501c61d018647fa4fdc9fb140624dc13c8a169fab3f542568fc2a5fb4bf4a11549f8bc21c22842d085206927ee4fd828504f624a24fdc9fb04fa24b29f3c39f04de18a49f3549d8e3a1612a4dd29f004e461c02c826ea933078413854978392519aa4ac1c906d51f560e487130faa0daaa49c64509194f262d493c8a923169490a51c18896470203fc05b00fd523e1a49130872701241c9548d867a1c3c3b89266a91718041ee54898502186c2218634a777158436e525ba776437a7a5c1452476435c9c38f4a8ef3028c129425f8bd2179c34c41978e2618740cb825f0332067492d41978ef21ddc3c687910632065c8cf54878e3a43328ddc71323760d9aa42c5d90bd5520e2fb912aa903086ca3d547f8796186c385860d0a7e1a4431788150f1e1f2428d819d082951f6086810b1ff12bde1c28af6a8ab1c443868ac48feb1fd4a2a45df8bfe177aa28c60928a14ede33993b6a39b187c8e644898cea1222a3dc5bd25b1120e34f84828ab31a6c2ac53958cfa4e529c3c5e5270d4d7e2fe935ea2cb0d1c8b245138ad2144a28ac56d0a29202e2e2880aa3ff11748ff547988424d1272dc28104f627f257bc5dd0b690fae72d8af707fa10141f58e44a8ef51dca3c83fd080a38c2a3cce370816409aa3bd041205a0ffc71d547588120fec71b5473801e005c04054618baa17242f550a3a8c212cc25a8e948ed703dc12a422184421dac3ca4e558bfa0f7257bcaf707da0ffc8374af79c9a0f9c72a4441a8e6428c57b8441159d460e0088019010118ae2ea862a9ecf3d9c8c184b509363baa9d2d3a5160551ce8518af715cd51c62278a38a8df09cc5304af7a146113421c8af69ca317349524a29835e14b23d0c7e70f41289e1f78e50943728a450d8453144d51b6139828114d544960eb84612249515e06680fca74b4e944f289ed89f227b29d2c50727491fd6a2b8273050229ca319c7110fea18caa2ad455142951ae4cd899104f62632a31d4632891384627e8a328bbf177c7084a099326284417b8a08943728842238a1aa8d31774210862aa8cf518c8cf546589720e3aa31d185288d4b9e04692e6810b0214992510193fe284c13d8a2e9aeb08746ba4fd78b823f5a823d1010b82170c7e144ab895612fc2549046895740bc2559028a8c33f0c25b8e8ea8bf365c1e283bf1b21365e6cb83c31f7551762ea945b8b8a17aaa2cc2771341515e560827714a9515651c827b14011ce60278738a137426c226845911c5426e46f844f1211379e24d84b31bcd41ee84d9083093a41ea84dc49b0966426aa0dc6512835514e2e19390a8a316ec891544f87d60ff47dc5445a88a113c22c8aaaa89b1bfc2ee93b527cd3ba677484a71da5512e17b8a42a8931c4c1b654478e2618caa22caad089a2b02a21d185233d03fe0d381b701fd510611b80b104a150fe09084daa87b08d40ae8343066150ee051824ca873118c8da503787e640daa13cdbf01ba38f29fcc5450af5454e2fe841d07b941b638387050bfe090c9fc809703812966a13828514b120c68a9906d1062)) (q (ReplayFast.packedGroup 6 0x248a5a3c2f503d63d8a57bc5f10c21042e0858c0487cb0bcc4a841db8ae615d4138410b83b633248c7810a83b7076c5c58b4683b7042c2b785751bd62bda085cb83021633241f281db0416306406d8bc70bd6171468e840b18b30dec61ac7a70e8600025e3cbc703b5306695c8af71991042e0858bcf168d2f1e2ed8c59041a30620edc10b168e076c5e78cc883b72e0c01a85c303ce1d843d283e51b12076c67a43e5892e12cc8a48d2283b70dec0ed410b821633d486685710aea0f741ef859b21b5076e31e8d1c82170f9469185c11706042c10d8c588217022c1bf8d11006a076c0f38b8b0eb23324391810b25962f1a1f2c067170600d40ed81bf0ade06b42ba8c5901fa086c06e909b19c20df42e383e519ea022c5c58cc9186a029c1f684651a0930d6688873d0e46042c5e3804924210f962b8857507ca31dc61a93910b7a174468e509ba13643365c58cc8a137173c8d14d118ae615d4027805122a931de2b885750c7a0f741ef8d1d0b36003420587bd19912e2e2b98575076e09c46704af78aea34141d983c119c24dac5a3410b821a042c63b8d5d1a212bd622994ce930f173495a497b811216420b1c163024516462c8858d0b1607ce0f982308b23079c48287590b221db411849059716079a481c349031d23c60af81d30aa6063a427c53d08e119060d3910c890b19c427744298cca19742da4427839e02e40c843a79a5e34fc1568d2a84e317641d440ff88520e9c07f81ed899a46aa07fc437269e03fa0b3c16729d103fe21484270ace09c42b695190ad62bcc2b48af5074e10dc23e84cd12ee4a9486880ff03da48dc92a442f8b56199a214c271265e4daca8a4427a3560e9a212c1d70b0509c613883a70dea1bc4376856521a509c61d3843704e212144bd84270c8a19042128429252613ca214c3a70ad2159c32e8afe884b0e9c213864512f6159421b884f084a5432213d519086e25ec213842f090a159484d8428885f0e241c3838529fd10a6998950329a253f42da83d70f6206f4a878708884f109c4bd848504e20e9c2b485650ace10dc4828aff1206130ca8683a52a324cc42da867109e606dc0dc87b10c021c22213c4850ad2159ca79897b090a09c41d38567086e109c918842f0c8a11f427488f1085254743d84429874e18842e38af6884f25ec2428271074e15942b38987036206f421484272966547437b86790a5a11f4478951115a9261e1eb897b090a0e9c21b8987219a190c84d8387074e171c2da50cd8aca0e9c4bd9175086e261c1eb8387090a09c42b3938f239616d42e790cd29ce2b528e5c48504e2159c8e5538f8aca0e9c4bd9175086e261c24282710ace16048e5d0cd11e145d6322852d035e06cca7894b2a19b25ec2b2847d0a5a06bc0d994f12a350dce182837292fb53f42da83d70a5d25eea7b8485a39612144bd854f2a1525ee24282710ad610dc4be917512f525f62b58271090a2b4406d94f4890b12148e5827108a2117456b83a7086e25f2242d1cb074e10dc242897d89865422242c271074e15a42b28437219a45d40d381a9035625f42e38484930b05a4353832e84e309c424b83a72356544ca8a442b8bb24b02138c42b04e24e3c2b4856713094e3e13881a9271d10ae13881a9086e433413881bd0aca0e9c21594b3019e159c21b951d2a1e10b41c395012a325342a88c387074e10dca8894d0aa1f1bdc274950eaa3b033c0de81b70aca10dc384951d070a0e941d385672a02171ca7e551d89ee1494216442b84e206dc37f842b09e954462c085cf29cf539ca885517926a115c51c5511998e0ff468d54e787f6100466649878c4a0e94219427184e2261a8d5c5cf072116061c385cb29cd09c624b83a70aca159c21b91ab0f6210cc1c383d7074a54641c88581109e16d48bb81e104e20e346138c152a2e227c12c8c42909f52cc322951c8b0310dc21983a50f620f5c1c383a70aca159c2c0884f0b6a5444a8ec641037213ca2c0c3870c8a14742da858111bd546e3388708aa2f160428e9508a35754641d384372a2e191437f93b30c4218948d585b4aa33171c1d355178dfe54342798425252546ae21b91ab2135213e2b3843711be238c8ba845d10911216427884d2a06544437f9331090a13caa88d4fd0e121ec433a83d70b69540e2d285a9074a53421d3c3a70e3a0e9c21b91aaa9d3058c0134b13895e53a21d3cb13074e545495283b9078a2cf21d3c5d9074e2c4c1d693472a215346998842d08660f5c0db94c70b690e9e1d3950329ee11f458994d1072254561dc83bf196d53461d3950329ee121423e8389162653442b383a52a2a0f5c28e83910b6a237c478838d29d95456a7b83a72a0611f45898391086e42b4a7b83a5074e13a45898567077e4cbca8a87b10352033c2f58c4324ee29baa8ac6f1279608a434655138bb24b04997551180161ef4997c3c5077e2cda1d3c3a729ed4a4e0d781b7265e14c21d3d503086e54341d386ff0df2109494984f2874f10dca8695072a0606dc3d883d9027e0e9c1d283852136009c58984370bd602dc9a0550f8362109c298550d89e213bc0db86ff0865542e2b58569160e113c56d55098ce213cc0d39486aa0f19c427954ab8e3252aaa81d5030e3a261ea8184370ad245d4a838987089e25b2a83c45108ba2b92a82c71d22e9540e2b3856929e5) (ReplayFast.packedGroup 6 0x3fd42e9805307461ecc3d787750e5633442398f8b0a1e4c8a2c8c00908160fe47fa84051fee1ed47f990c91f163e742f580890416089c7b98f1700a6096401a85909a4b102c004840d1ff613147fc84d11ffe18ec24b84051fee0fe47fa83bd1fe64b0c20d85d91f164cdca6283a9002a3dcc27083df0a1e11cc3eb84319f3a1dd466841df881600242028ff707f23fd469283bd1fe500260048431077a077a218d2cb179e35220efc009080a0fe420681df0862043480992c71d4110c674e92c72009077e80692c71d3d0436692841b0f7a002c00692e107590026004800d217d01461de8bcf1b5d00268a6840507f2103421885a31b520024260900d2026077c72640098862168c1fc80510012402c086900303bf37ac84f410d877a36a2004cda90862166c2d1914d07f2103400487bd00160ef408683ad08364034266900e821b40142669006801336a40868431229a125c01983f90c760b0c72d8f1b1e32181477e81df0112002272dc59b0b461ef478d8deb801636ae20d83ac80a34534202840d2026133480a82c31e3900261c0805109c600243eb84769b53453420684310b3636ac26084cd254a36a409687bc9b574a946d54431a29a10342e48431254a37ac6d584c11b5137ae218914d1cb6130420683f9080a37ac80583e108360ef48014e5b881a0fe420284311bd640341f0841b1c9910c62e4840507f21034218900d20260f84952841b1b5639361de9004886345342668125080a4cf48a684cd0b921ef409683bd07f23934161900f0862401a726cf1b08623c626f5d01320124d648084d758c8a35ae28e84929aa3171c2e48ffe9a470ab415f82c31d31347668e82ab057a3fc268ecec9054a3a9a688d19d01cd341617b827b28c533d686090de885f166c2174ce1801a00fc8db493999c224e41428a1899c30a04141896499a309649ad4ccb8b8a185a664c4b91aa132fe28e92a299730a2c7ec47e18ae647ca3e3d1ef0535146e2ce861683330f2c34a815723a2146c3f081990f8e10524eec4df26b2136a18ec31d053503b602094d481cf039c0cc80ec93b727744f989d5087a276a4eecd6b13b932d659d8b1f042a2f5a3f7c0c52381146e2bd87ef0a35103e304840e8e370d2c38d4c99855e3c4263fc1d5221531de38f837698cf1c7c93e4c41819a3d1413681c10c4e3d52411c5990b4a199a1b9c71f06e51d1614181eb01861874411874501d5309610782111b1930666ba8f6291872314461802690e321c443680269817100c2008e4c980b17e41f14b4784e62d1a5f4c9c105e629ea5e9c5e70bd216d25e3cc0b16ad2e3e9d081c096d70ffc1f98ce8966b2cd47188e3707ce38d259acb35204e0fb48124b3587fe40da58ccb191422293c13b8aac9633396ca378a22962b0ff45e34af58b5e4f8251fce2d1ffe0aac76b49f987fe102c7ac49f7893612cc72f45af8b5e168430b493f8b5a167c30b493b83c65262494c1d3290d08be1ae813d273a07c633982e68063310459d8929166a0854027893b0cb2319c0188ccb03e230942f88c0517d216f401781e70eb21db43b2822f051607ba494c929188207c4602835b06be27dc114893f13f127de5f4893b0cb2319c14f8c7e927f07c449d865918ce3104602835d06be0a2c4fb493b83e200c48fb47b588364daa1e3c0dd014d07c65f48c4103e22dac1e380dd166a24a43da835f06b64ba465c803119962ceca3d87590eca1ea41ce9107196a10449b543c7878e24a66208b3b041a2fa23dac35f06b64ba465c8031199607c45b583f918822cec1ae83590f6a09cc0f58a7a8f6b0d7c1ad92e9197200c466581f116d60fe42f78c41078e09f45f485bd162a51ea1e3c1f116d60d7c1ad92e9197200c46658be928f600d4054c0a90ec107c605182450cb2326458c8be880632fa4018835b06be07c461285fb0486007458c835b06ba0a4a0f8cbe9066a08b412680a3171d00c66208b3b1932091c6128c0503e22cd4027821504962dac018897b17d107c66208c99048e30146128b3b04962dac5f483c7006a083465c87f70ede1db43b3875903ce162c2e081f119a24bd434482c918fd10c620d83e0878f4bac0518be9006a4c1c59d81bd03560d7c6208c05041a10c40298cb526d60f1c20d8c7f197e040c11480e1125110c66128b3b180a08342c843c7a5d630141ae835f26d6106c65f83c708620d8c64c87b501c224ec17b89128f6b092c5b5443196760d741af8359147e24fc16480e10cb2319a1e3c3c726d606f40d5843108361ed41148be91882040c63f836318322f4c64c47b5a6d6106c02d81bd03564f32218c7b5037a4dac38387b101ee2dac9838c411972036c5f4803518ee332c2188c250fee1dcc3a080a48f6b4dac6208c050862332c63b8be888631714a428247045232641b18c7e878f17649b5839b070a1c1c0de806719921ec42188cb9086e03dc5b58be9078e30140f185fb21d60ae466843c786be0d645278a5514ae26841fb83c7038e1ed457a4cc9967606f40d5835d06be0d6420d92eb020630140518a3f0cb20b246334c1998820d7c1ac8c7708364bac60c8cbf180a18b452b4c7781b6104438381bd0f6232e407b8b6b006a4c7a60ccc4106ba0d7c20d92eb197e3014316944b1355301659d825918492f1e1c5883507fe0fec7304b8b808204ca5c1c1c50392)))) (q (q (q (ReplayFast.packedGroup 6 0x426c73c82a91cd5426e15382c11e4940de3e5934504dd404e28589e4a0231c242929010949f1b1c35f870881eb03d4041476788364c9213ac767149e09d44ad5011a97a124a801d003125d40361a1918a81eb03d407b94850b3617143b5825106864e04121500b8642094267bc40b07e633da804c5e10ce24b02190c6030642090a716c40907e633c2670c5450a8228c207ac05b201203d40408041008652142cd85c50b8e3384128825506364cf41df825f9c5a097a804d0090206033c9b5500980b64ec2446c88d110209ec4424a0785fa0bcc50350058bea17dc3845003942209e44fe4ff98a8628927fac59925fd3e2e3b78285125d39867308283050224624c5c98b04fe2b124aec28112b93d8e13f8ac09d333a644cd4f598ce64a327aac185269d39363e593db1c993c6e140827f12e11dbe4ad876f14213bf609090d69c9b432413549b7936e0bcc7264e9f8a0e2c2a74cc92504fe2722730c91113220a144cd44818902397e09f950687b7034c1ed46618cb619842da4e5b86920dc24ddc9cb067626ea726c2ef139134964bf8d25145d36a66d48ebb09663b226d4c4b5096e41526bac7cb2191349613f8ab698d70a0c1428a1297eb04fc2794a818df209aa4dbc9b705fa2a0251fced7095e3b4a4e1c4b509663bc240fd40f12e120660f1805b070a00fca7043e587ca4c2a3fdc67305d51eaea368a5104ee2ada3bac77504ea09cc4ae477594a209fc4a1472d8116029a04cc5ab01311c9640f872d0e491dbe1418aac8ecf09fc13989408e5b09d413989628e4b252413f8a568cfb033c06483e08c9319142c0463ba85609522c8cc6713850f6e1ed87b08a431b349ff4465819a09ba21ec43d28fd10c638e939e8703115c40c437d8cfa4eaa170cfa105563a5212fca3f1e99029628e941a813308e48674033898635d200fc1c101f6020a004c00908160fe47fa84051fee00cc7b9840d1ff6007c04c85db1d36182405182e1014a005404f82051c9a09b2052c40b001200cc7b983f91fea10147fb81df1fe6029402c864882c7180429083e2814b102c004801f1d3600cc7b983f91fea10147fb82e1081a3fec04c85db03c20e1c0188c6b014608140ee851d0a46029412f90cb02c6070401380fb0095097e12f8e9a85c3089412fcf17056e3f6a0efc41b29890776991916907bd0296205800907f23fd42068ffb080a3fdc00f80331ee60264290852308ce107420d8ff308da176c0188c6b0afa15fc38481c105c20ef47aa82271b4502660f08387014606c40db805d0132107c23b851d0246009c052855308c90296079804a80670024205801f1d3600cc2028ff7081a3fec1fc8ff503ba029404c841f08ee0f84864851d0b463e2ca3e8ff9242a02241c08ff300a61cb43b9863a814b102c00480a51fe6014c0ef825f1f160fe47fa840d1ff6181404f93591ff210442e98f9d1e2e0834a3d87590e4a138c1d1425f8112102c20280091fee0fe47fa81df083a10440528ff300a6174c1be81dd003e3a6c019803118d610347fd8f9d19a209643b9876f0f561cb43b383a3021251f41ce84e10a3a084c24a8fdb0d1652f20efc40b080a00247fb80a51fe60fe47fa90c91f160224029837d03ba007c74d8033006231ac2068ffb1f3a334412c87730ede1cb43b3947d073a14741099153291644ac7ed40a58012102c2028ff7006231ac2068ffb07f23fd420d9337002a018c1ef8523038215fc12f401f881600242028ff707f23fd40ef801f014a10c47f9841b266e00541ef44778132107c1ef44318012102c00f8f73081a102c0048ffb080a3fdc0188c6b07f23fd43ba857d014a454c23b8ff909c64c8c7c5843107ba168c2cd85910c930ef46d1443180a6174c205800908220e8c21887b28c7733447ce40a58012102c20685531ff5007e004840b1ee610147fb803118d610347fd83f91fea007c287851d0a423fe405290d31ffe18ec24e84630822106c7f985d300a6138c96d83a284bf102c202800908c63fda052c41d08c5007e206840b00123fec3ba81870ac6182438b801f0dee19fc36b401f881600241fc8ff5081a3fec63580310eea10147fb91530ac61c5c23b8ff907024c8c7c585f1011207741c387090c021af4a4583e31ffe106c00a801f0b7218ec7f9825f0ba611b43fd80db29421cf46d1802b014911dea5e8bf483bf102c0048775080a3fdc0188c6b081a3fec1fc8ff503c2176c0ef8ff90a3a2fd48a9859d297a19242be90f90ac5077e20580091b5211dc69281df09c20e7c2718ff29aa31484a454d258bb634942f5840b1aa134962058d251aa312746a84d25814618241fc840b00123fd42028ff71c9a08942ed81e10eea0e1c2068ffb1a4a1bdc300869929fa16d42b18643251534960188c6b21a63492726c0ad04a1349624e8ffe88ef102c00485db03c20fe47fa8387006231ac31c863b1aa23ffc2da85fd0c02434a0efc0090816368c01581df0416089478b8f9d1fb6520406e87590ec21f3439d8477000a4c220efc5db03be17aa101c2070406017413641df8012102c0ef8da28eeb102c20280091fee10347fd83f91fea125c26884c51ffe3fe42dc863b1a4a368c3da8ff309c63e743ba8da91ee537ae02091888eeb174c1c083f9081600247fa8775082243248788f8a9b53010402c822701011dd61fc840b0012) (ReplayFast.packedGroup 6 0xe06299855722f619542f9437588c611b41b9c0cf08690096387928280270dcc009802511990dce27f801281cb0954128833f0485029e389827b0c6900964618013a2160e14009802506920e0429983830712155c2f986550c6500961c183890da218ca00dc8c711f5004e0098533004215742ab890111f6237447b843d070e0cf442988e508760f2c99d829f1e75004e053910b00260e1446e855d11f6008448085330b62167c2d683830b4e0e243a284db02f621d400d833d10a643ec21d88e4803716c4012801b0706169c1c380e50702226c1b9871f06ea22bc14b82090612221c0f58f731eea0fcc70c47458aae14cc32a85f3087b468c1c0438591de16c42cf85ad0b4e142443a40218b62167c2d685a70ac24664468401391860e14012801b0042004c470850110e10e1646188d51196029c4618385087a140443980a711860e14465843d0a02232c05383850b6200943a2829706e60e0419e887e8e8b21a442382bf09a2231221ec90d067a03941c088a106e610f40e89277116621ec42c888b1216070c22b806d0e89232e461856111ad230e2ae850309f621ca1c2c8c311960fcc1c248f393ee392424e8e4e908f211c15e886891af23544798e0d10e5235627c84fd10f5234647788fb0a0e21d21c2c383070a0e2482984e3209d2336281887a90a7452444d8385070e23344298ea511fe10dc70b48cda38a23fa465c385071238fc2718e40919313fc463c5b10b3e16b42d3850b10e9230e1c283870712415c271905a8ea744f41c040a7a2161d4c05388ef0a0621ca45cc6730d192256108820d1b15029e0c380a6907f086c1068d76814f029c344917a8ee71a4438786b68be716c42cf85ad0b4e21d447b89010d225232053c7530b62167c2d685a7107e225443a85b1004a0a6418d830d070a061c45c80a70be61dcc46388c31c660adc6fd48c7870a0e1c76c82b720611dce7c882b71d0517ce1c1838520460adc76542338b863622053c01b0706004c1c283871ce63d0c7a78f011c1e00ec04583f30be608cc3b98741014e036c03e937a91730e0c1c484e31172231c1da8f48918f0e0c1c38389056e38047688edd1d0a230e04583f3006a170c2f9838f26021e7a45cc38307120ed48144895870a0e2446188b910d2134446282b9112923161c28389202e138c80348c3907e16c42cf85ad0b4e21d245cc3850712211c43482b7112b3f742718fe290d30e141c48f1f09c63c6241fc18722f61954281883e908f0e141c48ea309c63a7241fc5330b6200941c38389107e0a5c14c8f592392240447b8691291a0d041c0483f870620fc78b8fdb056e061c74d483f866a4a1c0c3855711f6237447b81c70ac2240441f8e291be60adc704483f87fe102c925475387060e243a981871ecd1d4e24b85b10b3e1d4a3f6c67305c91dde0ae832a8e6715ac2b4847a8a6b170c6a9443d8e3e44c2209c03512f50f4e37b86ed0d1907d62e981f48703232c1c088d710d20e0446b91c10702235c209918b119a0f4c05180e511aa225442380250036008400992590a6e230a209c3d30146235442380e5112a14cc209925911a10f4e1c088d7087a23442af80e5107e0e0c1c383d3118910f621e838111ae0e2429a90b5119914d6072889511aa211c29991330fda1ddc89d822d0702235c462873323fa22e221ec8d50702235c1c183892316469c4668609087a14d4464866309a918ce0c384da87030e04465443d81ca225430e8847107e072c22f863287030e04209c55d08790e0646286ab0826235449f860d234e028c21b90f9119a14fc0728895070e423c1e588c708c22354423883f0e160e048379154882743e446688c50a7e074c3558385070e161c37888d5127e10b43069087118e424c209908e90d31c640eb85850ab610f6464850910d103960728d23087a45848e0d19911a145868a480e51a46231c21e88d50c3623148da84370e22458221ec0e51a46470446688d711aa4524463843d1189470607291b5229243e423151a787060e1c41888c49a4702e48d34d1d9a4634728d3c349069a24fc12a51a383a231da3a3c7472265039663380e4a33b074493b4e6387e2422a70ace151cc5462e1c38389265545d60d49276a0df0e0c1c29087076e41fa072c8d5108e4524463861b089603141c18387118a41bc468846903961c448b088d7127e18342a2924107d641d405183b701c945868a488c7071242d48af88cd1172066629b8198a0df46644628847118e23542258383070e235c49f860d22c243e48ba88cd079641ba8bac8d50c1a1c2c42388c7089603141c390f9119a1a441e5853f234e423c3e29369101a232425986b2a2c323141c18387211a41d41e583ef22c2233287cc55321f145862a990929197234427f910b1195455640a874901cd45263148385070e036421a510b8ce24eca87cc15f2469385e13d91949c1b1404706867111dd383628093b311dd1cd6182867305ce069c88546a988a6183431945978e6a1f2a293ce0d1c2d03d68218f5b0562417200fc0f506be165c02d85d926d6521480492c10f960364314859b0b3a17148b08145270246f49d8947304aa0a64173912b09e6149c00f87b10a4a0f8a293c527069e1aa2878c50b139543367a6902f056e3b5a7c5cf8b144543061428a14a13f28842858992a137426c15f8d1ca137)) (q (ReplayFast.packedGroup 6 0x115ca4b88b68a273ff40048e2a82770c5c09d4151819e1ec209dc30f069a0c3c8cc85a9066e04ec2d481e503c60c3c8bf80bd1086230445f82790392187422f815128920bbc289413b8b5207940f1830f22fe02f412b87250b5a210c46088bf0392187409d845f02a251222d6c3370b53078c18780bd108a234ca19824f014618248cc88cf0b431c442d64559a332233a2a0c5a10b5217aa196c0bd04e60cb2297c4e711550e062b380bd06ae07940f08715232e1e643c881a307021ffa289c4e7115105463cb88110f321d2405e81e3288e05448f344e783ca078418387ec889302f40f281e103c63e247cd82591ee1106607f8ca8882b487c3df43818cd24f421a9c56d0f860d4c39884e708310cce01b8c1a865b09dc469430f83c6222a166c30906e106660e8920082a318243bc40bd82a207840f18f45017904ee17d8337110502f605e81510a820e0423440bd82a2220405e93af10561a9c224885a817b220441f8151027615040f281e103c64ebc94f826910761bfc30c86f910b602f40d881a9036e494419992770e2221140e688431082159c0cc82cd069e217c42c82ef267614e42a1884d24aa2152166c35503ca07840f18fed1f2a0b347be4199908a210c42581e3066a0ce4a19824f10be4bec42485590332215209dc13b107e054494f86f1061e49f4442430f82a2220409d830f0a16219a187c1e303c245d4134413b9102159c0a8854103c2078c196813b061e1f5494f82690dfe186405e9251100222b2187c15111020cb409d828503ca078c7cf830f1f0504ee38a854103c61a9c09d83350672243ca19824f253e4bec47186190ab20664483413b818a072c0f081e3253e09a437f86190df206c40db9251116a04ec17b887c82771c541a8879d26761e6429987c9082e10541cd83c909ea14bc47e89070cd604ec289432d82a2220419681e503c2078c94f82690df24f4c46046a78a8223aa196c54103ca0a1419691950faa22f435388e70a72459447647d5850a1f52196c54103c60cd419688bd2866093c0518609241122061c081510a8223a441f88891212186c2b681e503c2078c9d7929f04d2215c41586ff0df202f40d881a924a20ccc45888bf100249dc467480186aa07940f081e3050a1c4c0e48f9f1f063da4166c31105970c4c16582cd100120fe0a88541275e223c41f882b10b61124475483f83ca054494f86f903c6078413481b106661bfc92893af041600448c6911311020a0c4218841051620fc78e488183ca216c46088b5110221f2447c151275e082c1c081e103c600444848857050620ac8c6911291030a2c0368da690570e040a88541110220ac42b4881870205442a0845f089623a2431cf1d1e5e0a8473a482b888e212a3bbc1c506021d4a196c1e503c60cac19681b10df224ea35cc6ed22e1190619c94948abf0c04a54454181b218a449d438182a24ebc94f81e10f96078c13481a90de249fa0a8c8a30c821ae44158891069e225c1c0877702a2224c19b85410abe227c229933a8a83079429dd05f1e7e0ab47f743818d720e0432086b9069e225c29d88990a6614dc44e869b0fc514ee2a0853b113e227441ec719230120ae0f281e3068a45fa35cc6b90eef054444982fd10c51ae6453877711221a4c0a888930672228c38986b910561e4c4068af50496060c05c8897107a183414286b51e1e0b0c749482b914e05444498781039220f405c8af48d73054444981e30d72223c3c046b991661ddc448869302a2224c19c87130f26203435a86b90cae22649438881113d190645186411055223e0e4883d01720932415c5b30b42199c4159287113d20ae0a88893114e0cf432a877711221a4c4158793101a453c440c545112d20ae0a8889324ce218a3bbc1e503c60d0c3bb46418c820d3c41581511126228c41e82850e2652543cb881103c6093c304863108ae225a415c34f062d19060a8889303ca078c19a917f066e22421c0d199113d0c5e05c943282a3226c4578641111e22844408381112216cc0f285a10d561a4c0e8834911461c2c45986b5105620943bf878b05163d5c87b8ff1062e049444e866702a2155c0c748b38c1a225a457c641111e0bcc4314641860a07940f082e505c61bbc3204881910222861c088910676226e1a688a6911716bc1274881870222440f280190022221c41e888b060a0c24447886300f62204145806d06923682445c65503ca0d2442e48878e3e523a1c0c1e503c60e02353c1690d4d21fe43f849b093e3aaa43fceb3096a40a243dcd751e8921d631493da90e3176c113916e8ee3186c3a943678e1e1dc41b3486990e221a41df8dda90e742ac7da487190d237341dc8dd090d30ef41e283c320c51a9e0f281e30d4e0cca42cc841108a217c42182d110a11c9639289fa90a738847dc840b1f95211e6928c6b12ba24c23b7c76f1e363e2a3a9c71316951d167308e988be7004c32e866524e116c603792828b5b072c2d3c45f23d1167e6128c18887b1be436c443b8ce60ba21c4d0a91c710e1e37b86d8870b4d8c72b907107f2393a1c1c1cf0172515a1c0c3410eed006e14191fe8027442c00988c900364a1447d401b80264a144664013a216004c27f801b22162334009402185de1e0200dd10b1186004e00d801303121d4c00985b10b3e16b42d38875030a00841c0850911dd) (ReplayFast.packedGroup 6 0x15cc3f18860837f0d3c0d1c3dd018e15c442d40c787ba15bc31b8aab0346031c2b78564834715bc1ee86371556219c54c8337034615c45718533035a06d42ba81911956446443e40c78ade15c41ee8ae310ce2a640ab863715560d440d18575159a15cc56e8705037e0d3c574870f0d2a09b452f80c70c3e25742888353121525762b78705037e09b452f8c53121f09ec57346958ade0d3c57483370ae22b8c0ab8695045a0c643c5890b93aa1e44933487d8a22329a433c56f07ba21f452f86371556068c2b88ae30a6606b40da85750686109c0c8896f223209e44338c5290fb1beca1e41a38ade0f740d18aab0c6f1bcc93e4565838a27520d1cd5d07ba15bc43e8a990a661bec37985730ae2068c57485650db21f8ca4945658ade0f746ae887d1532068c1a78ae883470cdc1a8856f0ae22b8c0ab86950aea2b342b98add0e0a15944ea8139038a499c3cc87910346483c3c5863714bd21f637d81b506860cba43cc2ef1511219e2888c4a8a732aa429c8aae90cb289429c8a1e90c3446c4e8850715a1216e6a2850110af276429c89d290a3345c1618bfe8c7b18f45e68b93055a2e9231ed32918f60aac60743dd87ba15bc2ba885b07d20fbc661863d07ba216c2b7857508c60fdc1f488608c7b215c1eec5710aea18f442883dc90b715bc2ba885b197a0fec8ec485b8ade15d4231885b19da49cc2018b7690c349cc5bd485790ae463c4308cfb07de333a430c40707ea32f242dc85b08020fd4676485b99f60fa4685485790ae2e241fb8cfa90af10341fa8b7690a3166c2b8857522320f7c86d8851199e10345b74851880e10245c448458a8a20da420c5050a122752329ce770586194a41dc545267518d63cb88110e16187422f8634804702f40f281e113f6008c12c8ef51ef60ab47b74839881a3f02297c2f305fa14ba3fdc545232909de1618e9684b7219c177886480f719c4346402383ca078c7c38eff055a3e4a00cc7fb10b6257405e81e503c220e400c87ed10820bcc4fd897d04b500663fd883910b6257405e81e5004600640f08011108a20ec03d827710f221840f58841222a0df40998851250e140442b484585da1fec41c80bd10b618744ae830904b621140e282290ea60f1443c486183ca078448547fb92f6096c4ae8019002201f405e81e110f21fec037887d10c2219c30e822b03920bb422e87528ff701b43fd487983ca24323fdc20b017a21f4433861d0392243c17d830b0ea61fec21b845f034e521c43c497b92f615024fdc1e513ef3ebc78282ad1f3125f613b897b107525764ae8540927f078449f497b80320044184807d278d257600c81e1002201f449fc689045524ee0e580e88e231c4431a490f83c2167c17d8f04921b357c9248d8a92173d8477982ad1ed9242674a8e89055a39a2483c3b72709240630e875291ff172c77c48fd8b8e199a47dc063268523de453818c91df22fc0c648ed91da466451948ed8cc628ac283899691d73d041578f1491d3035c01348e781762396059889291c34e1c85694c48153037401780a92901237e385860d249923762a78585034e4952354c5450d51235e1a7819291ab012408b84c90265234e2ed81e10b8e1a1486994b311a3180c2da47698bb6089c2f545dd8bba527a330c5d300a609641d187690739004e0098660919f004ca0b48cd802648e204cc013013103b600980ec9197004c5e94429802610a2464c01312f9231e00994fc918b004ca7741678026059a461c0132935230600994ae816b004c05a48bf8026480a45ec013295922ee00991ce916f004ca6648b580264812459c013266122c6009933e915f004c91548ad80264a22455c01324e122a60099156914f004c90b48a38026471a450c013219d1b7e00986de903b004c40e489f802644ba44ec01321d5226e0099116832b004c0ca469980261a6244cc013218d225e00990b69127004c85c4891802642c2013c013004d16d600985b4911f0cec87b488d8aa61c82445d0c903ba3954a5c464d8c9a147c24a48858026434c301842891070994128488199323c0a42fd4c9266d1fee0f281e10ff50c462ce83108c831c3c32040a78c3a029a196c32d1119216619a909a90ab10dc58a484d841a3092425c03d17f521260e48a029087024c9f7430f8cea0c3a41fd33519690c7608e831c905716fc6644801839a2e0a3e1c1c9294d1c5638a945487b718841ed477981fe2ef2398c0ff189d1bae07f8cc08d4f03fc5a0466b81fe340a334c0ff18e116b607f8c8e8b5303fc61645a781fe2fe22acc0ff16f111fe07f8d08889303fc675438181fe33fa1abc0ff1a190c5e07f8cdc8627004c12b80bd230d0c462d293d4861f169423f42cb8ad61baa12ec59f1de63c1410b8d5e82770c5c187834d0276096e05e825b04f209f4469425ba82a02f209dc1e3049e1824126813b061e02f40f08f811eca097412d885b108a21241659467086e114c8d6885685970c3c0e6919910ad096e187825b039607242ac425b83c204ec7b281e31f02112461f80a3061e096c16587110e261562165c30f11a61c548cc890884b702f412d85a906260974188813b061e0d5c16585a711a622d48e18381086e46b448445a7861e02f42d39127086e115c8d688de8b53078c12781e503c60c3c8bf88bb062e210c09d80bd0c1223041a6861d04fa))) (q (q (ReplayFast.packedGroup 6 0x5b45bd4ba98d821b241744b15962a0702276c06309d92e9644888ad01412e5e449934a97274d949b04b8fa1920faa5c5c1e91676070444b87049187081c45f88970381068e00b88c282ff089c0d1417382fe05cc0e04b898e7e39d25c1c05b298a40da5bdc14703812de681082c31d512dde14885b4946728cc82e4a1ba4c2286a5b7c8bd09c52d4638b868c96971b14384410383aa040a5a3d3c311612d0615d8f409103045401342e185c2220259ccd83052a04f421d4b33856e0aec7884b2f856e3c2a591c1ab037a040a58ec5ef261d2c5608c8146953310ec02b807c8e7f0adc15d8f5a85c30b0c170452f81c200d439f872c84b714bc12d472d806a1cb253fc6712769293e21481ba94670b0c7604a2b8d2a0a5a512c22106d926a64e389b513322d1c4d44a03857a0afc74a49fb93f60adc14f8ea093f73ac41558fe089db13b490949e18b8a4ad24bec4c7235525ee887944f1f960f9c7e048eb9a3a23ac737424185e632e20b2c24102ca47824aec5c52909242e18d90fc91f7170c9d148f780c201740e044a391ee128c77584b91da1128e25084a31dad23de7748eee91db224c09893488137026c0e048d186b21cd437d869511a1234e37f85e102a20eb2063c0c711f5229e06388d28bbb031c2ee489f818e23da442c0c71109226606394c290fb031c8024867818e4042430c0c7149d216e0638b8e8f8f031c3e34851818e3102117c0c7045d202e06393328123031c0484755818e52f2384c0c729651c1606390a08e03031ca4146fb818e532a379c0c726ad1b7e063880a8d2b031c8f7463d818e497a31bc0c724c9187e063926e8aeb031c4534573818e44a22b7c0c72185144606386de89f3031c89544e3818e227a267c0c721a50ec606388988227031c08942e9818e1c220e0c0c70381076e4e384f9138906fe0df81db145a140451541db8a0e38420dfc995132e13e44cc41bb917a1a320dac0c711f60eb20d6c0c70bfe22120d1c03f2311016602c82272361042e2d2859d0bd5031e063810b03b62fca085c1bb018e076c0d68bb70586339a063c1b50346031c0858511077a453426781ad16a20b0c58e41b590c2068e27182e9036a06b40dd81a3179a12745e784db037d06ee1d881ba89c706ec063810b030e0ba40d685750346138c9b58bb685d306d40d68575024a21449b58bcf09b60ba42718ce705862fca174c1ad036a214424f81bf8ae615bc57d850b13c106b634481ac837706b434481bf018e042c0dd8c0f18f632cc15e8bcd022a0ba45c58b5107864b1c66a42e98376303c65982bd0e0a2f320ddc1bb037e31945f382c317560454063810b0aea0ba4020936b194204cc26783b51939123e02c847885d306ec5f382c31756031c08582e9258e3272174c1bb07862cca0ddc2bf03762fb42ba82e926d6219a23cc22508f10ba615f8b2303760f0c5f641bb857e0b049658b92836b031c085846f0eaa123c0d141ad835a06d464b81bb18fa0afc5f041bb835a031c08581b5192e2f841618187175106d60d680c7021615d40da84cd190606ec9b583b5191106ee1e18b2e836b06b40df8c63036a171c32380c70216199c3688636836b171c0d681bf18c6191c0f280c702161bec0dd81b50e02061c3e9913f09a20ba419886670bb608f400941bf835a06fc15482a5181e1a245f041bf837e0aac0d68be1037e0494144861e837f0a240d681bf07622ea430fc6890c790ec60638187021506fe1d881bf17cd0ec60d6868918f90d4e48a82ef123106b6063810b0c3e1d541a982ed037615cc3808575035a1bcc43e885b05621a540c38cab05d2138c1d88ca090b7031c085861f0eaa06b41a986f310fa0adc2b9857510b60ec45e184e3176d1bce2ba8217041e2ffc59184e326d62fca0d6c35305f60bfc17686f30ae606b488689c490fb2ffc27191a486a70d4c30fc2ed0de61c0434643538c3e031c085875505da06ec2b9870110fa0b9c174864711da049415b863717fe4694368814b09c623f44cb84cd044e0d4a476c2ed0e0206ec43e82e90bb64ef42e382e70c8e16d4063810b0df606d44768b93030e486489f48ed8ae615d41768701037621f417483b105ce191c063810b0562242c47688fd09a213345db83b5176123b6063810b0eaa15cc3688ca11956138c476490b856215cc2ba82ed0e0206ec43e82e907620b9c063810b044e242c3688b33077a3282485c647018e042c47e84d1099a14445db487d8c3e15cc2ba869510b60ec4438887d176e0ef458e487d8c3e1a5442d8871056e4694430c3bd1645216e5cb82b717a1187e17680c7021606ec38081e905d2216c31b88610da221f415b829f174a171c3238667052e133400b8bb10c3e0ed45db487d85da1c040dd81e905d2216c31b80c7021621843688b9305422f743238297002e23f42668bed0c3e219e1da8bf290c3218460782bb1725218615b82b91799216e1768701037607a417486950de61a32382c0c70216133c66a83b503b6339a34ac2ed018e042c3e98187255e2f7414e8be68c6f18dc34a8ba905622eaa34ac2b7057a31f231bcbe117260acc5f3461f8ae615d41d5457185e629fa0dfc1bf19660a9463d4511877a0ed459c43dd8bb617aa1a9d1a516460edc5f641bf855a0afc63241a38ae215cc31e874d10a22f0a063c53307ba031c0df81a30df6) (ReplayFast.packedGroup 6 0xcfc9f68df882a313fc1f5808302a246d458c48e190e20c2c61644ff81062c8c2e288e11c92020c9df8151003e285ca2e84650fea13fc2858997134e2712724c5c507b905460a88ca091c35294380940091a7138c5d4813a82a3238404193bf00b652149b588d327022aec2e285c7019e42b40a88c25020639241854c8999123c1a470c8e11941394e08a943e9aef1c7c3398d769c931f841754e459a3a0a62720cd1d1b0538fe48584da9c43246c4eb845f13a924261ae867310f90b8617089089c3342a47184e178ce2383a708cabb1995383e6bc91631ece1eaa686cd0d0061383637291dc9c13106c97093469c071c5c36c49859c9a2612700ce0123ea3892700c3f11c01165e2cb92609c030fe470f4dfda61a0a6a675c1c104c610ea66ad4a501052aee2d1859b0bd506fe0df8aba93db335467589d489fb020c06d8e1d1f4a00dc27e83b51f4d13f670e8fad26d61ed4208931f1f51076e4208d24837f125c0ed81bf050213f44f689f289fb13f474f4df985d211941904d0b850637e255dd3a515760a040df47ab8f564402194c24306b60ba41948cc2932b118c21a8985a64626149744771838a1dc227ac4f509de04fc01942f9932a342c53e82f90b2126a634e8cca8a0b141428489a89bf7136c26f84950aaa332a504c1cf0ae90bd617a8a08865b34141964ddb9bb63f526fcc28112c1269e13989a69bc317ec6654ddb896612bc7df4c998356062a542ca5d15ae2a945428c99139d3736454826e9b4f1a749824d81a4ae22ba28dc5ab0a3535e626f84db0a9e12525bdc49716f51cbe3fb872f257d35de18294069adf069c0c5452f87da14ba31ac2850c6917ce68285f29933071464c40b5886e02d25cbd3c9172d35762de8af691bf14fc46f48cda53e233204cc59b013132a63899488862316ac18848ab9a0a22aa450cd05114105963278ca881a303440b24d538896464a682d3af0031124e28e84c10b360f8c00e859d092521461af88509933187468247018bea1c02629ca1105fa264a51fc24722d109d613a9002865f0af415f8eb882c30584197484d895a213233dc67b147d2cc664c8b30909b12cc62947758eea21326a2cfc31e120b0c747484d909a284a39fc73f25392136498827913fd1d6e323884c85eb1d6c17a4b15a17a2c5269ec2bf05523c824ccc999138e0bfc50a4d3785f60bfc4e5499985fa0bec4cc4d2595aa142c4e74d2385ce4ef444b46778cee078417143e9816a422c72c83f320e502d61f480b48fc3094468e8242894b12943f0907c993332641fd840120593476128831b04a9345e8648250864b51cc1268325101522ee9de88ba9a070ef48114c99a082409c203903e936b0ffc68184031c6115c62b882fd05de26d264bcb6f00264a9a198c3f120710cbe09d832f06612cc6824902b07fa40fa08ec11d0381282e5988030932b282c4ca4b85970a325c14f8ff7076a40025c2cc99077e0ee414f8ff285eb270417a89b096ff2dfc203840917092dfe68c840b16fd343662d840b16bd342e18082f5136533066609027076a40ca684cdb3081636f2681c3ff205533fe1498489052933ee6ce8ced87863f0a667cccf10d133ae2818adc99cf210456a4b778a062bea197c23d16ee0cba66ec89309e513de03c88911126187c27b41c7838e270265cccb91a6e0fc469e4cb988160fcc6f04c6598ca36647b582111e1912fe84c84bf20f2128a05accb922a202d266ac4ff0a162742667d33726d646fa1ddc3bb2045330e07d80f3038119e633c82e885c304941704cb58b3e3c146b182151de9213632281228b3f167c426821b043235e212fcf53076a097a654c31f052932866548cb4813b02741ef4c6598ca36041068d6e842f085c1e28ca0842f371c1de9058841f2cec6618217041e2c7a664c3bb1e85330e59d8b2b04222f7a660c3bf0772408a65ed34b270e4a041d44cb9a0e645447254b7b89223d9a58ac35d112e009c0e0811d05d5282e50982f714150fa620183e907f6391218ec31d162918ce2b98b7a83d707ac13045638c66158a1ffd475207e0ffc71c4cb59f8a0ed47dd4cb39e123f0c1568f9c99573bdc6c84ca9877e0ee47db4ca78226187c26d4c9d993a3d441de8d6c99430ee46e14c9d878a0ee46b44c9987720efc7a14c97a6fa3d1a647cfb10786363a644ce8d05863ed2641c671028d2e262de8fd68e7f2e2439f82b91dcd31f61e183bd267131ee12f83c3270919de33b82e698e3229c34644e989d20ba2635cc4f0455319610d82151df5318e2df85c328a23d7a629c67b1ddd241e7a9890704bd313e2ed870498971c748be4c4184ca08aa616c465184b1bfc378868c98331a8435288ca981f3bf486f4bff8bb2531a1f3c3c3078a409a05ac3e71ca502be05780b497f7437c1cf4bf9835606f407e46cb839e0632361c6c30d952fce02e8206834700540d14bed9e6e3c4c1578e6c97cf43d42344bb79e6a2edc75b4be18e2e1bea5eec26305d52f4e4ce850b14751f8625d84a2897f128c25f90988ae315c44e341a38016068a33cc7e10cf216d255dcab3156a14042c841db83b6141c27e8aba97a3071c48c4bcd918e4f12365c6cb05d12f0e9f98ee0977b37e470183f11bf919ee25a84b7096242022eec5dd075919de33d86770b69180630082e8976f0aac7f34bb18bf616d25d5c63d02f2)) (q (ReplayFast.packedGroup 6 0x2de64c8827913192d462058d90946704bc4574a09836e541a17fc2f105fd23866dc81491d6122962e68a08910b173c504872090ab28cc7f0425d83c609722cfc8a510aa23847da425d910a288a10fc25d196a167c10f42038bb6080a58cc00f0f79180e2ff8603099d2c560e29448953b0afc80f42ff85fe2d42519d043055a3cba513c8f72361288e342867f09c61c2447e4a09899a0e42391c0731b1901a60348722940f0f0c1da8db493f3171c1ee49b58b9252124d3c2a31e0523ae5bc8f2691c30ae4783485982060a6242ac8a51f45214614b90ef1cbd0ffe4da83ff204d2136459842c906b50d45574771866e0cf454e467b909a19ea332c2bf284918de5198f3c889b43f425143e9906a2154605907f080a392a05ac0b507d2113458c444b92b6112c551456f90fa332a282ce2b055a393a248d083055a3ff2191c491064512fe84082ad1ff50fb66fb83ed1d7d12f6552833d15b1129625282bf054a3ffa252cf4d05523c5a251c85911d5123e9b389f8889b102451343d7835e35ba196c18102ea0702194ca23089a51c2072c08301720392192c6f103450bd60c1813a84e705f40b881c0837f0d74081924282d3269c734411da8d606fc4d582731391040e08c811c81cb05a41ac80e50206020c8c1938128e603ec2b78574845f044c099416981ca010408191890102015c17a832d010603cc07d9381021651cc31b911d02d204cc55d80570c6e4a1c428416986161a0c58a40e5979e040c04180fb01ca1184a39871d02d20d6466a913d18fe1dc4344801f04bd05a6072871d0106042c55d816922fa08bc47e85210da20952117c22f0616020c072810b28e60bd494588e11c2d08be041810301ca51cc0b480fb01e608bc17a4323897e128c25e84a4845f19cc1ae871d021645f4117928b0b8e23f42f586bd0de508be085801f24761a24707822f04bd0b5e2818ad0837f0a04a2c40e582d2040c04180f305ea03940df88710d0a042c34485c723064dbc6e682d681cb020c1919137037e4e044388abb064a332c0724323837e21c40b4808305ea0c2c47082d78a0a1eaa0dfc16901060bd400f8c7f247606fa117c48f05ae08bc14c83231e8908be16a8b7b08ca1eaa0b4c103010603ec079801f02d21c744149183270251cc8be822f157621c4708810b07ae1994261867f2796373424293cf065209421ebc3d7045f020c081816928e64e0407d88290e3a007c1ae8673247638440858d790cca1da49e58bbc82d3040c04180f305ea05a4a52832d045e2824332865d0cc62aec43886850cfe4f2c9c08dcd140e0d6c6658bbd84a237e43b54b51931e0bbc4c84a09845e0f5e00f83d6940f2aec1218ccb04a10f5e26d90ef04bd0c9608187cb08c508be0418169020603ec079835d045e0f5c33286850ed217ac9e587ed0de6360c18f832487af040c00f808301e605a407d822f27020f5a4eec15f140d0f5e91d8c2507ae118a0b4c169010631fc08180f3003e4e042318abb10e21a244ee87cb086a517407243d787ae10d20b4c103003e020c185835d24761a2426d816904bd0e2685483891c320fbc71a4a078aae1b2a0b4c2d721fa1d340b48cc285ff0bfc50349c5977a2f0c1fc840b1d990bd69c082f485f321f459742f582060bd4020918928e604cc04082f9250e015c55d808301e603ec31b885188c61f2c1218851165e0942428c05b184a4a9c21a90a70ae50be617a8103010603ec020808105f20d642b9856f82da31da17cc2f528e6040c04180f301f6010404080570c6e04cc8c1830b0ce642f4504913f223a43f40b7859d254a135217acbcf0ade0bd417c4771852e0a4c51593d727860c6c42844fda6b216ac6b542f98ee215bc4e280830206428c5a894a505f213f25a8c77118ce0c2a3b8c8392146020c63f856f138a040c21b82ed15761a2c3b884611a4a214c24a8163083a1bea3b8c3e110a62b5c56389cf0ee22a924cac1c50ea515be5a889c5010651cc8c1810301f603cc0ea87170cb61b3436786bb17c20a5c2c2856f08c61f2c45b895d132a09325f0c6bb0cb622c45f04b51a3062ffc1e992a7157638445a887170de52ffe0418bff0616171455d940097ff020c1ae86730b8a5174708876909f22ea42328da6938b27145ff82f58b8e4f2c3b480830d12529417a8853092a058c68684ce85eb51cc17a8e410fd92ffe4e2947317fe0b8217ad47327e20bd46164bff862239124e2d4732306171455d945d0bd622f459785a51bf6137c5ff81b910c23fd241cc9c51e0a3a2c1618fae87c717f41f14495892a387c41c8fbe892b125420384091c4912567e9840b1c450f5e4ee84db0b560f5c24a49af8aa64a12429ce0110a50bc617f82fb05e226ba4fccf4713f2384a5a8c5c516a2332a72ac2c31d21356e323866696671bfc3788d5b2795040e0418b23277e4d749d38b331a2e040a599d3811665392617f82fb13812d4645e889d16a130b67828e8b05563e62599d32502052cbe33193fe8c034f0c38445fd8bfa1802511ca2308b22882243c4872a0d28261ae8a089633391c1fb9068926f545c22a8453126d27165998e6905723a524d3c2c11e21265e0e7900c89ff0aa415f8f1c86ef2cbc74841d5885e4ffa081c0832a0a040a0a8d2950499040e5e78083164613fc0a8913903aa1c7c08194a500b20ddc064868304a2) (q (ReplayFast.packedGroup 6 0x38e6098812f004d3556a0c940c9683052c0a68d5485530aa47814a9d83ee4e524f8c8a904d923ae13e89528a2307a459d8510865f14dc4f842b5865e38e415a8b411cdd0ad615a82b31cf10cbe475832f1e6e0b0473640f5953a03d415a82b91e792a7607a8a9d1e5d3a4e23489770e7d38e615b82b105723b226d3c6ef285d13a626284e89a7f040c149444b88962ab2695c5cd147b0e5446b481d82b602820a8c09702a21734943839082a320740a88ed1147934a61618d5e947b025c23685cd2842185c9a085f7189a13e20a8c151048e45a44bb846b012e207477c85cd0a361ef4007834305324cf240ec151048e3be400c80970b9a184c38b83450da61b049528391117a207441494ab09b206ac9298e3921fa52fa40ed34108da025c2e6839102a21b4c1a28ef909b243f499e463792e62abc1428aea887b34ac69482c31a7d054604b815124e63a4c1d0415182a2025c2e68717087a49cc31b87bd001a369c9a7881d1d0918de77c846d0c6d262e13291b082a3025c2e681510c2e17ec4c54151812e17340a8855b072105460a88ef90c6f4d0431b4151812e49cc04b85cd02a21c5c35f914d282611b24c5d273049925d64bf844312e924e649c898b14793bee8d78096915f07e44574ef9a9a6025e04b8ef584520392752cea505c13bce4e0850b15553bbe20490649dd719c493a4ee9a48a3b860bc816d0ae525e600793928873113c21c845112f121d63e588749dbb3aec161905499f7014c67d4ed9930a0932765c35b0525059e0b385309d0708dc18948759d0621d2759c05b28f13a9619f82949c774b341264da79b4e1b62187c05b2821025e18780970172040204bc30f012e092c5fc834f0dbd025e18780b9012e0c3c5fc86de812f025c05c830e812f38ec341868b061e17142448bf91d4a517443084f90ba21a7404b4ea5861e17145fc86130276179c5b793712591241e14989069c7704ec2e2830f0bb21a6405c86830d162fe412684f91c7218a413393829bab1c648be4cfb84b22412487c90f155532f601780748c732284967430f8c72517c31c8e3b061e091c184886911424c2c4948eca8c730c3c34586830c720d641a5856e8c731a0c3458dd50c723acc2b7475f997a0f0ca604639861e1a2482386830d16091c92985c50496006435586d30d8211b46ed858503562ea437985eb1c7222c4105937b0c7231840f38cfb10061d7a6eac30f048e494c39283070d1211b49439285030e3752751ca171c33140c4a24cbd9b220ef47db4489844a0f721bec37d19790c3e2e28ea31c76089470c86890d161a0c183830928be21a41878ea50c2d0c3e76885e700321f2c04c83ab266e29fc4658489061e002c8778133094538667518e3b235a3a8c70c830928be3b469858ecb8a1629ba70cc22526823a8c2e2835f0f961a2434185e71c3221a446983ab242a5134275816f0c6d3ace01883c316493a8e2368ea30e3a1a0c6658ea58bf621f412681ab014639642c24ea3a33211b26ead2fd1baa31ea52cca59281522868b488a087574f9c06a80d90755228645094c50b324e32750cdd9055a368a108cf111eda08446ce4cb582ee32d274fc349084d35b610a820d1ad93a76a0484de9c331a2434585e71c3139660c28ba0812f1f2c1269305012e35d66ba92e8812f025c21a4313862609a2157ce591d8241741578fec8eab432412644e98eaa13a274cc18725093a5e1428aa49d2717ec1264e8983ae515a742c7cb08ca119a741d0c921fd28ce0988a329cef146c7fa85cb0b02508421a4e75816639ce05d80269cd30e7c86b92ce921f243c52f4e618a364472450d169298a2284a4882689cb3396475082c12029396615382a91dcd395ea5d80b491af158446b4e4f8362062e0d4818a9c9712647de49bf862609b24ddc9bb066e0cf44df4e3b92ba21a2474c65109a9034e06988e89c7321f4a3482e888670174219443d8de210f21c3c6ef070d17469f48466810b02142e84e358c3a46ea27fd00f07e638ba0bdc4ff27e905be0bd816f0381380615e82bf1dad304e0068c1289d345cc28f84e91c0138967a38f7f0422374270fc0a11125386609d86150d321b6270bcf391fd60ab482a464fa47a42cc32792629c1f225c1754e018eaa459a40ec81d1c0535ce6fd94488ccb057c295453b8cca14ea6b0cd73055235826fdd1850c6137e637685848d0337dc1f98ebe85f31a0417c4d3d806e384a27fc4ff27ed199669e8f5d054a406231bc6650c6d37568778f668ccb19947ad82c11ce936d68a28dd7081a34d26bcc29d05622f6a13ac38d04e914c646385309adf28847fc8a1c9ad7037498f4d0d802e4ab236bc6990dad332606381c1036a034c013409b812e026a657ccaf1992359a657c3b3078235a21d4c3a90756168c6574d03942a0cf451d40d78f62213406b83ae99ab2abc54682f713b121e643c8aaa98ff102c6ea4985813e2612605cd091a612ffe5ff8c0b0812102c8244c0b9c76101c71c433198fe302c2038330996b04bc0b580c7004d31fe816904907de40ea5faca0d0676286214dc29b256e2fd263bc0bb016622ea605d02b07ea40925ffd02d205610347184b7996f224425f0c43b05fd2f0e6df82c31a9512363aa848c977b2ef415c82a31ac12ef66d7829f1ae52dee7ed8f29055a40ba11ec23d0b69281e5038d031b65) (ReplayFast.packedGroup 6 0x22dc3229319195d122e0f1841101b600c471880350522188420e9025263e1cb48168741113a1d840d681e68523078c1b9825d013e18148bb8d752646009c45e86a10522122a238c2d703c603bc0f980e5082208a42f385e901ee01dc06d947920121ed423880311c6240942718035263e0ec4816447181ca08fc10588410a690b5e0f180ef03e6104407282290bce17a407b807701b62f7c7058f29006e0b5ca3c90090f6a138c796931f1e6a0ec628d8bb085af0394114937483e703bc11f846281130ec40448f91076a3e3a044c2d70b1a170c7188f7920463e9404481f287633cac1da8f2885af4e4470e8e311c3638cc01e85d319f506b62e085c3205d03be0728229044e03bc59191d726d617a42f381ad05ae0ec45118cc1170a191c59c88b11a390ec60728229047e475c0d6936b00f2110439f83b1241a2e121d8c73f241a21520d6c0e50452089c07793bf087649ec0d6802301ca08a4113823f23ae4dac07781ad16464d742f485e7076211c47a28b470d6e3c3495a8e9d17491ade8eb80e50452089c11f936b01de06b41d885e70bd211c47a28b4716464d741268f0d256a2e9472981871bc911c65d8866d251a146a1d8cd17277e285c1f589ec835b2c8c2f3867f0d0a0b5c21481ad10fa094216bd3bf087649ec16b40ef81de456a18ec0a303062e8216bc13b27c216bc367802384b6008a12fcb650812324211fd50508c24dac5e780e50452089c2f385e904be0c740f1823f0bf622f444e928a847f1c7423085d1219203cc07b876b250e08fc01892a7178e061c67b82d7096a0ed45d9423f81ca01e403b81d706f24a1c86481e30e3a11c4448823f046e22f41d8928a88e30cd429981bf0226040c30f81670da20d0c42d8655150a0b5c43f8cd5136e2fa43858a970d6e20bc3c782fd137a274423889d285af0b5c4e74a85a736149c53fc2b713891b46368885b984a3d9c232885b2736149c15c838490b7374c170431d83c629fc3388a17251606e432286030b69097e38e950508c2174407285e926d62f3c07b822900f2082c06d8251049a1b4c95a8af51e3e097c18e8031254e2f1c1da8c2928a62fba18ec0e500ee08a41bc950501e611845e782271e8a03dc12886090bd21c742e8824d0da6508430b85f7121201e49b592b515ea3c7c12f832d086e075c0d781b9028e216c267861f194e3d9c542425f81ca541407b82510bd21c7423085d1049a1b4c95a936b179e08a412f8031254e2f1c1f983b519ad097e072950501ee094438e85e908c2174412686d30c2e24242fb9421256a4dac5e784cf01e6075c072807701ee094438e84610ba20934369851b063a2bd403c825e83e7174c0f9425f903a009c089825e9c2f41d483483f520e5380e2038e629b5718542f585d70e2e0ba435d868c995f42bc815849b20892e4e2e28b6e92f717646d548dd8a9e11f446e85850dee4ea2219d2cf0866082213ac35f06b209d2440c2230f951dd602d924484eb09d43ba437da70e0df21a2c3451df222041a28183039e061c9428bd0920f0d2412a4345868a241c04b918f1725241e1a2888181720952308cfbb1f8e3f3c7488fcd12f617bc3084345910202e40808345120e171404b86130d921b0485f86f30016003c0088b6f060e51e414994be920f22041a280b9020208949f08251195e118c3e585e70bd20c1c34184e327da1084006801d217e241a657c251068a4dcc0eb8e89195e03f2440c0b90dbe4dcc12881cf25920e0c4408caf995e41b427c4de588824cf2082c1d7019e11840824dd3954a2b5c13d8a5c9b5b3b7479c4d7f8d3a37320f9c25900a607ca697cd2f001236b22a0cabb0a821714a2e8e11117a21826b6c31b1a7d34d66b68d7e8d7b23f435e84ce99734cdc3af4caf8192402a63ec49d1ba5218e9bd8c7d10c52ef665c8d34877732bc6f283bb05722ef414f83c11ffd0eee84283bb055a0ecc7ee4de59bca2152329c65320363d7c1558ef098c7318c8914ddf83c201940134dd7a7ba4f2a6d2c13b0d32380a6b4c6f5243918462dc861121c243626b0cd61054a0afc6d74b4da55a1d7a58fc4070a690eee1dd8db293f700c41e18b1e90c74dec75083b51ad1148e4fd8862813b148c04e4b29812e094258fcb29169a0ab458f4bd197a204026becdad1ae20ab46f64d699ad236941568dde9acf347487687e097a34f6407e49c7848a4dca400c80117a1258640089c70386258241aca391442183451d47718ee220d24e3c80117a2271a655ccab1dee359c1068d7c9b9f101c1f88ede9a6b375c6e783f91a69351e0fb87ca9a53351c6948d9c894b129470b45398a7215147874bd183962f42515cecb14553cbe87993229e4f4b8ca14881e9e4340bc1568fda95e7159c2b5856d15e53c7e70f8a1686970d2c36781509e3b01140994f1b85e62a0a0b0c01d02c2090a78cc9c113ae3c5e142891a952f1a4c3488a969e1f14e429b8abe8eab44443aa412f825e1442786c61316dd3c1e2fc8c9725693c0636681d48d031a0475d4eff853e407277ec2b5223a21720d6c5a3035932be65793769d93497415a4dcd8e32504a4cbcd051b99220605c8996890f04fc24340999a0a02620f2c1e511012ec60f18bb09673191c59c48c383c2230a5d2c0791749234638f88d090bf217c9564b8b83c22e2a0d6c1e30359387e0d781b71c3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d743a0880700a2403c58e872c80a3217c7bb82591f1a4b0c8038051076a3ffa274c85f1eee09647c682571e4a128c80d85bd231e3ffc425875d100e13fc6d780f7048a261480792ed07e209f427444ffa31e3ffc27f83b7200d13fe792885f1eee463c7ff884b0eba201c12c8f8d04ae128c80d85bd2586403c97683f104fa02e4274c46d25c6091489e44a390be3ddc25184e904b209247c644e990be3ddc27f8f2509d23ffc42587590eca08341ce900712ba025c11544ff9e4a217c7bb84e91ffe212c3ac87650eda128c10682491f1a09641ce87f7200e1ed480744e9a4e6128e71784e91ffe39446d780dd094513a62748e2f10be13fc20490190bf2332c3698ed889d338bc27488f71ffe128ea69885f1eee39446d7804f1e4a083475381490e7232f42c584a30e6e1d943ab82471f1923de42f8f771e4a212c1e18761076a36bc3a090070f6a23da274c85f1eee3c941068c7901b603746d78e511ffe14d425683b5096a126c80c90071d4e405c759846d0afa13a242fcf2510be3ffc2e483951d4e0adc2448fe8920f0f1480a48f79c5e3c9480784ff0e5922fe11380e4916f463c7ff485f90be089c44a485f8786217a44ac3c31b5d217e0728dae90b72f3c7ff471b82d605dc2b941699912280c0b446dd91ee52d2071c0e312e11b6e1428d110f851b5e60991788d3313cc09d88e707ad18ae21b844123ae4d02309ceaf1fbe0aac796425391524fb20c8c191069e09d4129813b0e2e179c2f486d68c23008c9f540e981d224ec4b042538b8e09d40c8834f02761c5c2f38663070e1a6436d914d04a6028c0c2824f1742180a129c71704ea0d3c2e3813b0322179c34c86db070e46641a6915d26820b3434482530c0608e41ae8c8d07ca31321a6c1cf069909d60c8834f0276184c13a83878cb6232a1a6c02317a109d61a6809704e90d3642d91ae84eb0d3c30a819104ea179c6d24275869e1b1c3098615027606ea0c8d19910be064405c82750c2a025c124871b279611b49a083dd04d61c946268daa84eb0d3c42f8191017209d41a685c70276466432d8387116e22a49f2862a870f04ec236867f0b8e138c2ec808310d10d360518e591ad109d613a834f049d09d60c8834f0dba061488193bb0172217c8cc9323069a1aac23693410c2206ce42385090e8906461a781910b8a09520c8c191069e158442f866327760e1c04b928c8323217c8cc9321012e06449e5846d268236ac0188275189906461a7813b2642184c45e885f012e1c5c0e7868d0e2e04ec36686bb113a06440d986f290f306cc64c485fa29a463c2e48a3c90b749cc69548559c0236b2420c06f125d1e862e483dc8ed73bb46e78ed307ea3b32368c56b0ad22b6a361c7a1071d1ade5fc83448acb00d496292d88ac700d40178d2c89cf306c8fc8af689174d9445a80e4890343bc947924688e33c0c44a8f60885f34d488944138df6320a1d8cddd177a0ef41e1906107f2390a196c2270f950b5e0f487ca85230f2c6a9425b8ce6489211fc28106020db20f9c343236d071e072810082cf025c48340ef9ca2025a053ce4918a5008e07280790bd21ef401140a184f6510c0534089811215945554089839a071a011c0890046039493d80ef01422704079c2ef1361028628580a101df03941138229272a022411f89ec8143022401180e524f608fc43c4089804603bc07285e90bce08fc11484630142107404492b50bf203cc64b408981de022407b82508143022407780f704a20224072823f01de118c07b85e900ee01e405081670b5e50841b984710855059e050808901ca03bc01180f70bd2179c11480f3049a3c343678c2481e749ec273825a8143008c072927b06ba096c0b3823f01de118c3838373085603cc04480f7036602840dc80ef01ee039403b94a301da541a0b3c23f01de118c3838373085606cc04480f701ca08a42d78ccb174a120421792a68113039407780f70bd2179c11481e3011200c497580fb176217ec28d8707192d03ee67b8ba716e502260f180e5044e08fc0778463004617a42f3807700f208a4209808901f622dc61240fb81ee5084293876b284220c40c38a7e8113039403c8077044e179c2f480ef047e118c20981e301f603dc148825d2012138c1d88831116a217c0b385630ed5008e07780f701ca17a42f3822700ee01e411481f30112008c16b832d082725ec0568290865b0b5c0f1939b176219b428d865b184a138a16bc03116ca4bac1f98c8a8047022407780f701ca01dc114820b00462cec0188b6517be308c61d825907e6104c645805312f63212011c0ef01ee0944011808901de07cc07980f701ca17a403c822928424ad42d78373071209342158e1f0659008e04480ef03e6039411485e70bd203dc93d82d70dfe19cc33f900906e609440118f0685af0b5c9cd8bff083a1b0c09d84e285af234c20e824d0da60e22044c0ef01ca08a42f385e901ee01dc10580db05ae0224a3c900909161a1435b825111a615ba35bc03116ca2f7ca298c22891703bc04487b5201210ac16b80e5045203dc03b8079254e1a3438b8af508e3387c45f8cc281130b5c07780e5044e08a407b820b01b6022216bc1f308e20b5c38392eb06e50b5e072820b05ae08a411385e70bd203bc03c807701ee07cc238848b0a6a125c0f1823f05221be4459841d184a) (ReplayFast.packedGroup 6 0x12065d080a310c203ec01883f308121c0c2408b6b18de4b74383d28b08d912062e28481260631ca240c5c50e0e1bd41ae8a2b003a3014981848081f700c41ad835f286203ea432c333173a219496e8c5d05862f5a432cc3905562f5a297cc0717ad0cce0ed852f16be219462d8333006210241f98c55188e1b4c4f043338a5e219462d8247183e076c5af803117ae170c107803703ce0ccc3b04865806214bc5eb85c3041e076c5af835b06be102c4328c1f25d2159462348658b8600dc0f3876108160cce3a083328a5f14bc29981db10c24c5c018835d06be0d644a888a508122dfc04b8864914b076c44ac86106b20d7c18e486596762f8c5b1486180462fe2297c52f262e061c6008d1f055a31ca297c20f262e076c0188b3b06b60d7c0c38861006e2194600884b0b861d643b0876d0f521d0444a88a51a32334461892e919e214bc9698d00914b091c1998c30912b171c5bf8e2d0d9e4ad2432c03110c2083c20488650a6a2f6c3448b3b06ba0d645ef82c905fe2cec0f4835d06be0d64115802312a12196256803090c32f1c42fc1db17410abe9a0846d055d128675d8ec51d86128429a481f8172207c365485b80e201cc48d4857883644421f6c3ed1d810f1e01583c689fb2e74452883902d21b4c36f4493892613041cc800d001e13f241fce5f25a120a638d9244900301245ca471b83b61c6a129c1e304a516ce1fe8e028ac316cc2b0469b8e321a6a2ccc9610aee2002100c2070b4a07842cc89f10401035e45980d69043171c51147e380462a6236ac045196902be0e780ae8d3b0d7c675467583c623422b0c5a50ce909762e3825c868f1a742b083470fc51a6e34d86d4869f02e41a787f6903f22d49b247f784aa1d5e1b9824c8e970d14185437380460dcc124810086e717ec66582490e960dcc30a85fb03c61adca2e43738c2a09243a585fb03c60dcc35bc717117a1a3401186b686e7185412485fb03c603945fc871716de22f437985d910c21a6c2e8932306e51d2e01185fb03c6378435d86c504922fe437980128e2349cc04b462d81d61d2c38846258c4a1c4c3878aea8c4b2ab43858aae89ff18942ec842c805b00b43ab8ed681c718b407143af81ee05ca1a6c41b268d07d697390d509fd00b62e487bd001607d48c7802d1c0a35641d787f7077a0f1476d8ee7266e25ec1a684111dc64c7c7784807a20a23223fbc0db01be11b477343af8b921ef4005918f03ea35643fb8ef1100e17641d7933712ba4494338928b061205423fbc5c90f7a00340058e79231e38141c88bcb103e3b6c2ec83af266e17ac208820b0ce21c74a3d88dd0eb20f8c3d487f6903f07d41de8d589037010c8f64807877a3b6a3abc1f5078635621e8c20b01c907d65e78ed703ea0efc77341f583ea2f3c76b41f5804603941058227045239e474a8e7f1d72212c3ac876512f243741e88edb00a6174c1ce81f50eae095c16382c91d0e001c6fe831b06e20f921e8c0e51cf23a541138e7f10961d643d4802300322f2c02d8eb30f6a4dac2ec94111dc61044702808b220e0fcc1e88ef10bda17145c986168fef441c7714737853e001a271c41b25f50d362e2834d012e1224271434d877a0f0c76d8ed7231e42fc00592ad0ce24a2c1a6846c83b320a40ec815089c717340338bcb077a1ef476d800b00221764956947912ba19c427186df045510d69d69315086a1bdc9134173a822015402b81728ceb19d45e646fda64638ea36cc1b705ce2fca197c8570a8a0cba2c3c4ad1c950c7697192e5103d076e18e80a3231e19640ed92a1045227ea18ec1db063a1c0c945431d830a028c8c7865903b6206c18e8c5d0b0b0ab461c431d8306076c18e918f0146196429d431da31e00c41ac835f041e028c40d86f503b61bf436c80b914de29642a185450a69083e10580e5107d076e344820f0046076c1cb803107862cac1ae835905fd083e0ed835d0fa62cec1af83590d120c741078725187630e459282c9029a263a18ec0e503b70e5c01881db07860ed41df84cb09a206ac37a858503721c0c279835d0fa61a2418e8587165635e45054587804610ac2368cda83b71a240c281da870f008c4bc41db85ea1c1c0de804503b64c4407b807d00b6060c0c88467086a39dc5dd41db872e076c98881ab0dea161c17a8031070e3404327c02326810e1e1fd840707de341c67485cb0bf20e1c95a41db83561bd42c381da8be300dc8e945378a6e28ec29f8a208a6f14dc432458b82ba193c195450f9b7e0ab46cf44ff806a4bba274c3432479138638f83051171128e6858988847f481c410422180e607143898221047d10ce930843287730ee41e28d9288f7176c10f43a9844a1e82118c1450c7101462fb84ce800f014442d8007077e4052028cdaf120e001e7d0885f1eee3c9410684a32036001c3ac884b28f63ffc8c78e2e800f13a480780511e4a128c80d85bd10be3ddc106876d0eca1f341ce9007021a4b0c20d8fff1f1a00f42f8935b046238bc00180072232241428783a90b26138423d90170a3a40642568b1e89d313a47178f2510be3ddc27f884b116d13fe2748e2f00a2217c7bb8f25041a1d643b2839d200e463c7ff889501ee0c3a274c4a320363c9442f8f77041a00d4a3d87590ec21ea43a092d280a33c94251901b0b7a217c7bb820d09d238bc004947b0ec2)) (q (ReplayFast.packedGroup 6 0x56c1ae8111022a06ac7ec81f115220a2c53d41fb869e09d437f86f9287a2a440ee8a7b247a09020eec1f7244608dc45d41d5827204bc0718f1904ea34140b0812b06fe075437886270c52188c2258be7203e0aec214905c83ab09d468281a307762aaca0c815b08da407a0adc34f04ea096c5f44139832218dc312834f04ea341419e8771155a08d48f181ab01a250f48b492230b16393c87786f70d1e1be455183fb14f602ec135861b19ba07a41658aa6825f256c097833d032225ca097cf19025e038c033895b05fa07144b8871304ea0da43ca874f029e0494095837f0272142c4b741399a0a0eec19290f4825f0d3c13a81370272253c54e896a81c70d3c13a83830322396c31b812f02b607dc0fd83fb03ba07541bf865701c5075613a83831cb63c6409581dd06fd038e13a8d051a9600b40ea8eb701c63ac4018937f10410eee0e9855d22f247ec739819283bb09d41a7815b025e4a1c0ee928703f607dc1c18d05056a17cc214862b08da06c413191eb06b5077613a8383069e056c0fb812f068618ac236835a82b708ac1a7412f869e08ac018834f04ea0e0c097815b03f607dc0fc81911826100c1a18187030605e491e841504da2eac1178239009200c41a7827503f2341445385e9119615840ee83bb215a527423643bba66e119c1dd441584ea0364131825122da119ca6288688807100c131858b049e07547644403806209b48de825d1d910fee4db8be905fa3c5a0adc6290bbe188c0c88ccb1106060c127412f80620d3c13a81f703f234144608a331c7204c409791e30df218a42ef815b103a222c2ab852d26a64aac5d58ec887db0074741437f86fe2b5a1d9c33722be2a6a1bfce9712d10d7e22e844312cd0d7645788cc86b71cfc9598522869f0d3c011838304e90d3e633876e863b07c4545427598ce09d41a7831c84eb0c7413a835b04f6275c57592670f321f241ae8adf06be243c28589d686bf238c0eb9505086210dc56791cd0736121450b811b036e050c451802301f90d761ad827504f6140c4eb435b86b60d74487428d801e0a34691435d8a1627021adc9c1250e0d662848aa4859300c438e807b0c0223f213ac31d1346142c487871d134614248be855d14b9097e25984b50059014601885c70a421b34028423f8b6642341f790928427084c1de83b51b81084e82783c31b85083e08589970e4905860b08ebb231e058475d8df7041e2f3c6a6420f9cde08fc763820f29023a32107c20f078a3b02107c1611d761d843a087590f5208fc7638e6f006a0ef475e810d25a63afa0b0c161078622fc6a64161878635340b08229003e083a0b0c161041f0ed475e41618786353473e8e8d1d52084c737884b0eb21d9412f801f0bb217a41b88e8d07863534107823f1d8e093c12a863b103205843028ebf07e20c720b0c13b0b6a090c350816084bf39f412b87cb073a4dac75e420f86b2083c2e490d10fed08fe018825f047e3a341648ec104ea171401185410ed2119c16687cb063909d66a68275041d0cae011810085930cac164835b1d750b2619582c9227a4d0212fc27504bd0cae72883c51a9909d693985cd049a09d494a425f9d76097c760832b26820d6e1e0835980463532195c25f1d8248cc21282c99d7608fc7468f270ede0f041d98d4d044e3af43e5936a84bf3aec11f8e8d04be3afc164832b227a0d64233876f065a0c721acc37301ee0932195c23f08c611b420880db06e603dc7408df725ce00dc20a42c9841e353212fcebb04be353419583330592119a199c5f9020a19f497d93828657118c164c41b076e3af212fc25f0567008c236425f856617e489e825f27fa1d5212fc23f1d1a04ec233876f063a10741058e8503f6088c73782b50c92128211fc23f1a9a394475d825f1d8a10241f783fb1bee3afc76082b381ee4b34478846c84bf097c11f8d4d1ca21b3401680971d520ae4737429da2a610742a8846284bf08fc6a68e511d76097c76283ef13c23afa12fc23f1a9a394412f89e10d01097e018823f1a9a008c0b9423f841e1734939824d252a083c2e6839104be3b14331823e84bf083c939824d0fee17341c885550ab64c8c23683ec847f083c93987f71bee100c1fb8ec11d7e11b441e86fc841f0f0c75d4051a84201420edc2b1053a0acc73541bd888a117457840fb81f646820dccaa51572183455b41ab846a0cac0d8823e81f70dfc04587288063076c1ac835f01f600c40dc930b0356206c75141ab837a00c437a85c921ea06aa0edc0230062463c5fc41bda29a00c20d5c0fb006206f40d5835f06b2350c76840fb81f630ec0ed868918b9076e5eb81db05862e720edc20f03b63172107c3970061076e5eb93170b0903ee07d82ed254d03ee5eb8031072e0adc5ce403184be083c43081db01f600c41ad870306be093412a88a525d217ec7168b6b0a421c1a12fc20f04be19645cc8b5684bf083c07d81db00620d6c1af8b6907e6328c974824c83b7076c44a820f8146217a0edc25f01f6307c1af835b25d2311c01882c903b62d7c01b808b01561d043b08031041e14ba164c87901462e8212fc25f045a03eca1d8ba084bf08b407d81db049903ee199886501f62e84051889481f721941998ba10146218401883f316760d741af835901f61714452848112a20b2412f930319152296051809701f5) (ReplayFast.packedGroup 6 0x19821acc567155615ac55385691552270438e88dd06b10bc6178820b01ca0bb49f58383036e032c8d8843a85e30bb4a5282f08d3336f46dc84051a6117d6794840b1e69146661285f50026508227bcaf123e22c021c2c38507f2102c24e906a88df4bc41284365876203543af40cd8f56211c12b80cc824b049403c8c6725f904964d2812506ca0bf452843658e3e04941769134824b1bcc52e89a514d6466453684f70c1a0d9452887210a6601e44a18451111a299c348846f0f1e0492237c8150c6104963388079128611444d2806f06ca29440e187510e9209040ce819f0a32053c237812506921a621b2c079128626940e1870106ca1e4c40686f30e3a29748cc943714da299c46f8a6a8de71bcc4d24701867a064453646fd812e095209cc0c7266d01e606689a50a1629a403c8361027203343d58701134a0c045358b150f2e204438e939f1952298a110c2810441033606681390df91c0609c89ff019a1bf607293ea815f02bc96442c985fa0bbc4d9413982720b2237ac83101a90b264d282c923321bce2858a688593008c16486df8d120d12164c9a50046142c5348105059213de2818a6480f3221c05e8a510b2201e42858ab480f354142c88503156619c4230871d03ae033405c943727d6222c0728b8300f213dc11b8f1e8dbb176c96a85b51152181a13bcbed04ee00b41d7c2ab000d09de1568276837b06f44ba403180620eba36ac0310e951af601893a6845f00c41174173806205ca350c0311dc1026e018809a8d2b00c436e434580620d12340c0311725150601885408cf300c46b6466380621af232cc03118d518f60188d3e8c6f00c4786463380621b520b7c03102dd0be601882f8891b00c4246462780623322311c031144d15be018856e8c3f00c441046198062216212ec03104b9180e018860287c700c41f141038062040a057c031015d09ce01882728bfb00c42fe46138062234a300c031175113de01884f68bbb00c433c45b3806218ca2c2c031189d15d601885dc8ae700c45a5456180622dba2adc031118506d601881b4818f00c4063452f8062229a296c031113d13ee018889889f300c443e44cf8062219a250c0310f8d1206018880a812300c4048446580621c22225c0310e0910960188700882b00c443b440380621bca1fdc0310dbd0fb6018869487af00c431e43b38062187a1bfc0310ae90da6018857286b700c427c434f8062226a192c031099d044e018811285d300c417441c18062070218ec31d0a122dda18ec9eb09f6278a171d25508fa28a2168ca550a162682167c0e510d10b1601882c503c6180c34288cb0e12191c62092f302ba210a165c03104ca229a162c5c7104617aa144c2b71d3509d615c802c8483070c8ea41d5844e21a2071c0310e3a31c206ac27501c61f2c0ea80d502722704233850b12522aaa071c34f044a089c07141bf801a0fb20adc343025f08d412740d5806207541a782751a0a03540ad82ed025e06fc06681cf27d646d405c824123c601dc03c88b5044603bc8cc92870ee208bc4778cc308ca51043128553112618641b481c5136227644de89d1152e1e220dfc15b05da04bc0ea82751e32071493386372332457c0df833707660a144aa41bfa7f61e74573412f8f221e2c09781bf03aa0d3c13a815b1e3203349f580b90482478c077825123321dc44de822d13b207ee1458314837f04bc3ca877f04ea07ec144813903aa0dfc19e812b0cae06fc1624289a50e0d3c13a815b0482142c573828512dd06fe13a8289051606fc1a181aa83f706440fd850b15d1090606693eb110250e20fdd2870a122b62097c0d5136204bc0c88a8c825f1aac06a81d5025e1e443c581d5069e09d406693eb0172056c8f180ef04461dc453c850b04a2119443d8a89045a1be4a1691b9150d06fe4aa8285153504be097894e81ab0d3c13a830703ee1fac0df80d483ab0d3c93d834f061203520dfc0cd1a0a488c0fb81bf046e11944488c4082b709d406a8139819a184209ac2fd17d1035672d80d4825f29ec1428a8a81ab04bc1a180d481c317a452740d5869e038c113827501c204d409c86290de21bfc097803104ea09a406a81a908ce5044922825106b615bca02897681c304d413a88750c5204bc1a78247048a08ac9b5803102720fec13a81350c5204bc4bc846705263ba41ad8bb70c260d7c996897101c238ca09cc275026a1bc437f834f03ee488c172936d046a04f46c1868c826b00c41a78275026a07dc911922d04de08d40db822b05c625e44054135825e0cd478c827507f604d40c8863702b625c44ad894f12aa071409c93fa82b7064431b80e3026a0fec09783351e3209d412b81c302b60a1453d8a91051607540f482cf0f0e1e0c3e4878d062a43dc116872f22d2354c55141d5806209d40d1834f0f9609ac22585e704ba119c922873e82b709d45568a8b15361e0409cc28b0f2a1e443c2878b059e48a418a4135868604be09780e31e32070c1a78275032218dc09c815b050a04d437f86f90c5250f454d81d515160b441208cff15bd07560fb936d18ee077402083d6826b3c640ad82fd032218dc09781c30f021e543a782850272038c13a8d05034604d40b0812b06fe0eec2858ae6826b09d40d18067024a0104519814f241a04d409b831c82b704e40718f19069e09d40ea804103f6))) (q (q (ReplayFast.packedGroup 6 0x1c043f48809057e427415684190b52242c33440a580fe014c06d847f0b4e124c051837308920b041c082c30ef20ab426280a489270b041c0849308921cbc2d342c1858219ac2d382c3057e1de40c384188583103484a407f80a61ca416080370816129c3aa849d0582014c39485b908161b2426084d90aaa2ee401b85b908160e3c3d387630d920f0c1da8b3f19b20104011807f17ee17be1058c068aab15a428e86b715a6106c26283b51769136601b85b908160e3c3d187e90e021e7c3b68c03057e0ab46568c7521fa242c1868c11186513060298729093a0b0401b85b908160e3c3d187e90e020b0c60180530e52127416085b908161b2426080d5189113062b485670a3a2b4c2ae8ae2858313643b3849d0e52014c26088d505822e445e287010fd2202415f909d055a05845cd890b17450b0602985ef0ece136426088d5058215540868cdf179e0ef45a24555893a1ca406d80530ad6159c357840d0e021fa440482c3213a2f5499187710d36183a26cc7670bde1274394805309b233bc87287d10fce1c0467992c7058113663b387290ad6159c0868783229a1e1c2428add0aaa4b2c26c45558ad6159c2aa87808f0f154c0e98df926a11e0e2b4856b0f061b44583860d03222c223c1c10d09091e06586860d16151dfe2b6856b15a22b1c20d84848ee32b6423e8ae08c1f183c56a476f8ada159c579847d15dd1d9e0298beb0e5215242068cc705862ebc15f8187193517be24e80530e520fe42f785488c1f15a42b5856715ba11f457145ef8ada441c3dd872b21ca1ea440287bf0ec61d0c1fc85ef0b721ba40cd81a10dc61d9c3b7872d28f6006c307476f97fa1306260914c8ecf0fe42b691070f761fa494c8c030e5f15b488387bf0e860fe401a92bc893b014c24b872f093a12cc5898393198d127624b872900a612742598767258e1dbc65d94db0b56304c9ac476f8ada16e464a4767892e12cc25b8757a29a2eba24ed2b1096612723aac0d518a11d462b5856715b91d2e2b6856b27311cc61fc840b19751cbe25780528667022c2b6856907ee535c199472981b61ca466680db0b92014c1ca8c0905862f22264c4c929f11ca606d80530b7e12cc3648cf90e130ed467187b507862d22380c40d25311bce6b58c428d6f15b42b4856b15922b2c23e8ac68bf7309c0468cba8a93035462144fd81aa1cc21b9c5590dd616fc25986c8866715a42b383f70a9504b60a587db0a1903d6a7587a281b7014c07a80db09fa152409685f9021a43140069325083a301400891af0b9a4a942b5856706661c04236854f256a1c8441e8a3f12890cce2fc8373066650048cd92b50d6e1fd2096c4fd00a603d4a69812d16aa16361618b58825b13f402994d3025a0b065dc82c317ed04b627e805301b646bc86280d50b9a4a941fb82c1025a2d0c2608b44858303541fb94d3235e125c160858d09822f141618c028b1b2f041618bfc8583022c2b6856921ca1f5c3e887630f7202341ea858d05822e4410d92d885830b041618be5048e2f522a4c5cd072a1de416185a689fb03d40298549012e13f42ac86eb0b7e1b2422485f90b8a17ea364c3f3079e1edc6c44681876a337a27ec4fd0b8a025c2fdc6170ad6159c38b807b0d1a22f409d8019280623e227ec0db0d02025c02985f90bf61b246408cbb184e02343df876309fa2faa364c0db01aa17e434083f307860ed459f85d319b11a0607a8b6d0d0217e42fd8abb16ea2d7410586f28d0303d406d85c50d92025c38485d9184a1a0430b470981ea2db4383c3b516e11c06462926c8de702343df8763180e2d62364c1e303c202f45ae825916b51b062ac866b08121baa2a4c0970a91127624e8cc48a93014c2598c8105722faa27ec5c103eb086496c40db81b603d40fa8052814b029433441f596c22f640fa84fd18ae10242a444fd89fa310c5b081f507e63124398846708360ed462241f583ea315c27e86c883eb07d42a4cc430b9a0e541618b9e83eb15a42b3882b09721e8c3f482b90a9230f435583fa81b703d4029837301b62d84610875717b207d462486c10d93025c15c8c3c8d8317e433e8e510b9a261c9b286c90da61b0485f8403229a00340089383100e30120fac56d03ea0fcc1fb8c4318ae13f66f182c309f903d607a8bd900a6092c15f8c3e81eb092c12480ff0ad602e4939809701ea49cc04b824b08da119c89e9169128a0d5e38e807a80a71c0469386f3171a092461b8c0d06ae1c0469386f3171a317c9398cd300a62d3c10d83b7180e33943ac84e30f52023467e470388c635442be85748de71bcc67e8053169e1c1c66987030e02349c1ab87670836005499b47078de633f41ab810d19ca014c1de8b4e8de71c04693870919a6534c8d7802d092e303437983f71a4252dc68a94d9057a1f4465887b9048e1c1a029c3570e02349c2e980528e130fcc37945d3804611b44ae822920124a2a029cc0d19ca1c046938e5119a615b42b585c50ed2307402985d307461ecc3b1884b18bd1c1e0468c368e031c046064703876e3392380c70319a60f0c38043cd87e20f32382c21b03cd1c0e381918f17191c0e3808703077a3392381c70106ae043467e80a918bd1c065a78701171a2f3c669840b0de51c06380918f19a51c0637984071a4206240c28cb1057a00b2379c0d518bd19862b6856b041a) (ReplayFast.packedGroup 6 0x656019841b011a00dc05284850ea103d607f86e903361d4a045c8dd0dde022a042c4ef1b4e13c201bc03700a617e4597403780a617e406385cb010a19148b392a3006e149409d85dd03225082042c0530bf20214063c5cb0d8a185a042c0010066014c0468085083a031c06d85f90b9603d436786bb0276177207ac1b500a502162fc85cb010a185a063c5f90066014c2e5846127fe006438c86bb032a0ba2046c0530066031c20e80f50afa1194268808c81eb014c268800101b600cc063841b00a632fc24240c780a6134465f80c7090a03d2063c0c7025b118c01940c7806602746a8857f0afa031c2ba40f5800215b42b58aed071a2b2206dc56b0ace2b741c68afa814b000401d840b0812346a046c8fd053a198a019c0330ef200041e183b50d4e0c5c0118774806f132c32288fe806700ec00080370ad2159c019847f0816023433584bb01ea2d4a046c001096a014c0468381098600ec000803308fe102c2dd85690d92112428e8ad28067014c0468381000200ec2b58567014a00cc224868907e60f3c2d687bb096a04b2052c001071615a42b386c10cd612ec052854a806717e49ac801d0065023601d800100a612a4a6c872b0f460dec23f85cb011a1b3427e83f3256a1122046c001095253643e887e7071615a42b386c10a9619aa00dcc0306662fda000c0530036173c000808d072225f426690bf001a0044342867f0cba17f41f185b5251e176c6ba8250811b173c2fc8b2f07210006029801b0b9e00ec1ea808d1892000467c86cf07425084160400180a607b4679840d179e2cfc06e80010e821d84a408bf6811b014c1cb808d173e07b41718bc4811b014c2b681ed01b6125c26383331a1e53643e887b9220e023468d824718650f56029801b0b9e0e5c01d81ed0722125c1ea83331772329415e8bf687ab300c5e282bd195905be2e385f9256a1a1444e86bb0805006e02985c70036331c375803b07aa1524206816f19990f5601d801b1886331c65d82e387ee0352045c6ed05c5006e01d80530ada15a400d8ccd0b961b342588cbb0116146c29080970bda32041ea87bb0fb6199c029856b0ace125c268850d02962eba258c05309271b340dac5cb256901de20d805b0e05006e01d8493036a2cdc00d86eb1aa2118c233857d01ca01dc2588575196d06d637584c5197602746a884630afe15f41de8403036a32da262c56d00561bca249c03b0926006c375841b196e12c61de8023166d124e249803a803732ec3988beb0ada441c3d488050f7e1d8c3a186e90336068437185bd28f61cb400d90e689271bac23685690ad6154c2ae849315f214244f444938dd615a420c87310836014c33884f488332b4c28489d2879b154c0af81d303190da620680d4869b0e5c65b416f8bf24ad429086bb0d9e1b1409d84030c921604042841d0ae5043e1cb80528077014c01d8b55021e0e5c5b6410f876a2dc408783691701043e5ac803b16aa014c268810f076a2dc41c5803d069a124a087c3b516e200ec5aa855900a615b42b38497095a126c5c08b7d25f2191495184eb29b62dd45d68b8702de154c0874369895a0f0c58b84d90799043e1f88423159901fe31f810f0e6500ee01d8b7509622db420c8558807712c45b6803b00fe125c029849d170e0da40288b8086d312c45b683ef06d112c603f849700a615ac2b384c70b9e2df4a6c87cf0fb24a9458b81490a1901fe06d8b6d007601fc5c084b1098a0f3438344c581b6124c5b643cd8ab21ed45ba8b5907de127447d8b870f4e25743b185ee81b746ac029407f80a601fc0f68b6c80ff12d403f8b6d0076036c58b834d0e0d0dce2e5942106e50d365b685591d6615b42b383cd170e12745ba834d083617845778d510afa0ba21e6c0530d9a0dce66582c18bee0c9206dc07f07862db203fc1ed00a701fc16080db16aa1634029436981aa2d8206dd2cb01b50b068c780da81db061466f40db81da0f0c06d40ed80a601fc5b680ed0306183a076c36900a5036e262801906e601fc06d805305822db46668cc7166e1abc1e680ed06d3451c5d740ed8ad2159c0b581770a9a0da43f287a90f9a129c87280ed19890f3616083730bf50b0602984b30b520dcc02983cd168a0b045e28c0303060afc65642c181b60dcc68d82c10076127467980951c121a021e6c0db00a60f345a48c091dea0ae464943cd80a60b042dc85550fca00f43d483cd076a2c845fb87b517e116a6029837300fe2e0425c85a909b300f45ac44c586e619a4262869b0582036c26c469b80fe008c58b4669858201fc03383c316da03c49f5460fa9ba2faa2fdd4ed00a515562df85548b73101c94c44d981ee2c9c26c80d48b53014c2df807f01b62e1c5c08555880e1b0c94c44d9968a101c5a444c5858201fc5b680f7166d129e04a80930bf50dce1b984a7098a06145d744c5894e451c02944af87860ed459e841b0bb202740da44a7894e0b0425783c3167e0ed459e84c1883625ec04e84630afe031a257c3c301b62d241f880d5164d129e160803106e701fc1b98b6c88330f0c20c8b16893b0f343db939686e701fc1b98b5889270f0c58b4419876a1ed45b8437380fe014c15c8b6707863bd458b42c180a601fc2ac85a705861de415f8183083102963f487a311f6169a03fc07f00a6036c23f80a50cd6169c1608381095e)) (q (ReplayFast.packedGroup 6 0x1bfc01194571bae03de1a2868c81eb008c34486f90de2017c9e385d508c2075c2e3851901721754011945727bd03c62ea86f101c24532076c71d08c5015e2a28a3480ab504402b805481b705cc94240d38bfa215a063c25504a20d0c0c392e90de902f605d804a80ab015413940a5856e09d2048c23f1c2d023e2058534811b16fca32408b843608547334085825e1c9203fd0e11ab901f616c82df045501de323831b1f9200741294063860e08aa02fc5c7080617aa029c2df0bc6081c00b84a080a3095c05e88a8800300043ff403783ca348a019d1691115009e17082d51071006e8258f33055a3f92002c5c708ca16d2000c005000201dc00d4005804e00cc000807f056e2cb2000c00500b6000401f802300f900160138005006e321c15b8bf0806f00140198ef5167900ce1e1801b80362fac02980270d120adc64040278002014c013803325362eba019c03302ee0002019c027000202cc0198001008a014c2b685670306061409d8633255608bc0878cc50dd6331c2118499250a2bba019c005069a014a013c0050002014c0198645006e132c8b3805f03a6009c048806309d6060c64f40278002011402984cb0c8a459c0288019022e4bdc01340638002014c265864522ce0114002856d012a024c906809109d606146368cdf185633641f7882680bf000402f817700c5017e0008053099619148b380510032045c9518045000a023c06980270ede017c25680ec80c700040b5800100a6132c322916700a2006402288e50381014608b804505ea05ac0bb88a3115a050c0e0403780021de40288063006d01fe344805280c700145da830f000100ce002800100662ed4031830f006600da031c0330ef20004028c0f7006f0f0c58d40338786014401b807f006500de0118001008a001402986a7167a171c07c80f10bb2044c2f5868904564de473493551bbd00ce01e80050002014c00c80850d4e2cf42ec806312f651e459f849d169200cc28d803680c700640318017008a05ac0bb8626810b20a4000407f8002126c25681851a1d01462d3805100ef0f0c5904051800a000407b877517e100ee01d86cf006604ec458403b8b5e3fd401b40338d760c92002c053000a19140008033049604ec45880370b46175c7fa80c70d760ba201bc8b10b8e0b042da40338066006c1da8ccc800b00cc0028d13000a006c6628037076e2d0a01bc00500a6171c00082490ed230bc5fe8c170cc23142019c01b000a00cc1da8cc48067006c01983b50dd500ce01980370046014c01d897925ad00ee01190dd00460064000803f07363baa01bc033000205fc01183b500a6130c24b8019000200fc00d85690ace3054663874b0f5e1eb43f487b9094e119c2a5854d07ea1ac465d8c9b083e09cc0be81710766239c44b85b28067006c1da83bd166d00161da800100a6001424b8499093e1d5c1cb8185198d00161da8001000a1f3c393874b00361bac60a83bd166e00fc07b93128037014c2e790d1000100161da856d0ad215aca6c807f08ea11cc00281090b260e8c3d687b9006e00cc0008045077a014c2698c69094e006c59b40378002463c5d7403380023c743ab401b8e360792000c01b076a000200dc01b00660214046857f006e000401d8053095e01dc5da84b500a2153c2a8851d06e61dfc2058ce280a3000400d8033010a02342bf84af00ee00ec02980f50816014467140858076000406d840b011a00cc04584610109022e052803700020e2c2b68ac70d6e135a042c03b0002036c205808d014a006c019856908ce107420d80ff010a022c569871d0ce2121c26740ff8076000406d840b011a00dc1e686d081171c841ac80d501fe15a40d086e32476022c4e98a8712da0bdc2d840db80360234019800100a61c242fc8ccb02de375400c40a5806e036c000401b806e0004052801b01b712d42568bc4803700ec052819501b60f3c3d4879f000223ec00d40db814a065400085690ace33cc06d854b0fd21e8c47d8bf6814b023405280370799029601d8001014a03d60468033000203fc374856d0ad2066c0d086e301aa2b2c2308ae512da0f0c8a540db806e000425a8bb8814b102c1f9805300a233e2046c12d006e03fc2b4819b03421b8c2b3808d03264d2419a80db014a2b8c06a815f0d7a06344ea896f03a20d641b587990e92090206dc033006e023402981930d9e16bc236848b0d950236029808d0d9a1824299865501fe1ba437385690dc6159c06d8b110d6620b4408862f161d036e029808d0aae3c02046c12d0ace036c2ab8ce700660004046803a81b700cc000803b0ad2159c571808d87e6102c67c841b076a338a01bc033011a118c0da808d006e07b40ca8053007600041f9840b19f21b3498e80f501b6061c09d85cb148214c41d2843483db02342b38ce7036b03d4046803700a615ac2b384d109960654294852b0dee06bc92a8adc81eb023401b80530ad2159c07a84d1032a2b8a07ac5690ace023457f8001071a2b8a046c03700a615a404684d109961c840ca835901aa06d44e986d115ca435c07a82f7150d06d635c8528832b000401d83f3081233ca046c037000200ec029808d07e6102c2048cf900a233ca046c08d0aa600dc35c942c811b15a420c4037806e02349424037811a00dc052856d0ace2b34019841d00a6065495185250649) (ReplayFast.packedGroup 6 0x4f4785829f1f3e1f4c86b842b194106b67858fcf035a0ae47d541ad9dea4b2c6cb413d91aa517c011945f0eea3282091c7b11412035a090cb4111c1047e10c821d1b1d014636386bf08061714369813b0d9a00ee6128636807300ec32d851a805300e4014801710e2007400781e10cfe08fc93a813c8073006c01485c7002e52d42ed8209001e07841cc86850cfe197416584c70852014427c85fd115206c4303812318324aca014c00f217e21c4014801710e252d4105811f007200c4161812082b30d5c2364121a05e410c29a90850c72077c81e83f307e238f4124904c807320e408f8017296a082c2ed820910e2003c85f8257006204846b18db3035a00e429a875d089e1df42288286824310dc1f3411f802e52d42f481210bb6005c1048159092e52d44388031001e006c1cc84ab023e07740d488aa83bb070406c9215140d04860ac84970062003c2ce83990241056600b85c7092e176c104800f003607840ac88a923be08fc43f8685064a285c463848c82b3006c0ac875a824312ac0908276835f171c2f5413da55a281a088c231073d040e69883c31c6100a66b183c31e51006e00d822700c2432c0db81a7035e176c01482dd020643bc14b82930cb2051c325823522d24ed2014c1dd0b8e006c0d38227036e00a407e90cb035e176c13a9277022230b414e813d036e069c0d7800f003a0e642f98b8a853b432c00d81dd04ea089c50341118036089c86581111002281a13ac0610bb64ab4a1190d7047d077600d82272196176c13b8111027e07741de8f2b28465314734862904e90776865801b044e04fc2ed81dd04ee0a741de9034853b0444a1194c51cd218a41e1835d00923c820eed0cb0036089c09f8277055a0ef47ee83c31e4217242648049053a13b40ee8e68853b432c00d8227027e069c0d78659184a09dc088827586ba01241e18b7a840f04fca1380dd1c520ab4705413f8a1e358a014d0cb0052432c103800f0bb6069c0db81af003a2e2c09f85c70036089c1cf80511bde281a103c06103c239d209ec08d2616112c0a28e18811b171c03081b703ee22ac0a3823f0c8a1212014c2770306217200dd0cb0052176c00d8061040e0b748d881b700a209da014c5db01ca006c13a8061040e0b7409e91b1219606dc14e8f051ac621740c18e0b005209b46c0824700923cd406e84971e5217d462c40298bb6516c441401b84ea176c030820705ba04f486581b7034e0394154822f1e3a0b0479b8f051ac600a40248e0b16f6217406e81870036102461a808c855309d42ed8061040e0b7409e81452196069c01882771e0a4b5c1548f310de2443424f80cc8553176c0f0861e84eb0aa42ed8061040e0b7409e90cb036e069c0f080e504ea0b040188c2d0556367c10d8e7501ca367c07e8e2901ba24c409589108583176c0308207027a46c478e82cb28b6094213ac5db01ca0aa4030820705ba432c0db81a710ba27dc13b850f0306061c117821b003601245bd81ad04ea12e4a138eef1c790aa62ed8061040e0b7409e91b12196125c14e827705523c840248c251b010aa613a85db1bd6018410382dd21960a741e1850e853b01848d881b700a3171c165865d00a209b213ac5db00c2081c16e813d2362432c78e8e5b0bb6516c0668251059627da139c16d02f20702129c9c113ae246c3f789cc8343216c420899281ff463c07f40f18b920e44943846d08c6033c2e492a527d502be05785c907221ef4006918f04aa09440d0835b01e24a1c23641a18df20c842448e84815f17243de801104a622c41c881a100164a941ca827307f6261c13a92ad266e108c338928b015e11b213ac375251619cc0078297297d09ce2e487bd0022094c4588391034200348c788cf0bb6175c74286010fee4c146bf846c84a717241c881a10f7a00442d285ab0cda146c34b856101e211b4945834b1b9909062368467251645a433992d4847f4b3c165863880af14dc50f8057146d0856174831f090107b66b781bf99c228ec2a38a2c836b0af415f802c83370ae439b4195873e08aa0bbc0d51b1905c64ce9279133505be0e5862c821b16f42b2403182de3adc7368e8b00623aac0b88d4b231e04346fa417180622f3c755416f80623aac0b881951d6217340bb8d4b0f7a52dc00583bd1d5a51e42a085d9255a08ac33890d71cd2184c31c8239199500c60188eb702ee05ba018c03102df0f0c6a5403182de37d40ca8eb1006205c20b7c40b02dd05c6745819b1bea3ad40df8eb702e246bc06a83f71d5e235c4c34171836a05c46a541bf9d16066c6fa83691d6906d6745819b1bea3ad40bb83691d6d068601d865f0a35066e8c78eab1d6a0654758819b02ee352c74580d507de3abc27183b71d59066e75a918f1d563adc203816e832b0efc7558195231e37d20cac3c51a9605dc7458eb7080a03520c9c1bf1c9905de7288eab02ee3ac40c985d31d660c94321803a83270ed4756417fa45e19da0bbc3bf1d5505c61e18eaa82df0354745410d81520ef47578ead021a03542028eb082d7195c01641438c1a0352096c2bf0551044e33f85fd0009043e08780a51785043e6b1934d1a8104261bc94b107f503fe12e825081f3037439c40f78bbe0942078c0f50046518407b8689127e5184231862101e103de01194610de21bfc07b40f5817203d40eb84610de2)))) (q (q (q (ReplayFast.packedGroup 6 0x397c0c1920d1eaa06140bd853b0af20c720bdc045030648340bd40c79bce031a0c6cd3b18fe37a20aac24f03060942096c12d215504361fc810c80a71bbc029415386020882017c02f0e0904c600e828c8247104c17440f384f638d2045c08b1cf503ae30a863681d328ac16f821481970a8c15d8e6a818300b400382a104ed02ae306854701133834a3340698a8a3c8a015c70d27f100060c889d918ce270419e800118ce270405389d501aa03048ca4001819608b463389c106a2029c4ea89d70322276438580d50a660cbc2a189cf0056104430d8447219246a433286e10d1e11f44de89d10672465c3cc87910f921e2c000831909ca067420b402b8322276405389d5065e032c1168c6701122704435886f01aa273407986b10d5a465c3cc87910e921e2c0748131123638840918517137a0c6418a819d02aa054c14580eb136200ac6a380ab132601a439e413181d2028c0c889d913ae03cc35686b1139a029c4ea8543139e0cbc0af8533019608b463389c110da03540e786bd084e48fc4e383430a5a26f411b8197134503a60c889d901e61abc35686b1139a029c4ea8543139e0cbc0af8533019621b406a80e9039e1af405c8427031a48fc4e381311c4e14b4955809f0cc903a606a8c671382029c4ea91970f221e2c3cc8749019608b40c889d913ae246c71080e90c6a06744d183190a2e26f2079c0c101aa319c4e080a713aa09748cb8797102218c44eb40cb8196029c4ed80d508c60772065c19113b2032c05389d510da03cc0d08533065e150c0af89cf0d7a1b2c09889ed11da0f6470f41a18182319c4e080a713aa06444ec80d5067a4652079c19113b2319c4e0833d014e246c0c889d913ae319c4e089d501aa465c31a82468197319c4e080a713ae06444ec870b0146032c05c891b1c4203cc0d091c3048d068605180cb032227644eb80b901e6246c05389d50d62496412340f39236319c05389d5032227644eb80d5139a094c90586b10e8d032e0538c67011227044eb80d5019627344ed861b04ba519a065c0a3014e27544eb91691346168405c891a8183029c4ea845913ad029e4eb819113b21c2c06a924f1382030448d80a713460cf40f99494814f029c06080d513ae246c22e81dd08ce493c4e0819113b2351c9109169136226f411683390c821e443c581fa814f030406a89d7123611740ee8467249e27040e4819113b21c2c4c981a11092268c3e581e9014e2892060c431004606444ec9287139e493c4e089cd0182195c19e80b901aa075c43693eb019603cc40f900d079a14cc54b836705da004465c40f38726003495480f3030e323a060c9d7032227644c9833d01810b6e9c0837e8183035465488170f360bc43fe406b80d60304941425d83220cf44ec4247a2d2268a0f9c79710221c4c94b413d88da077209ac61d1329048e312808901aa275c4ea89d9123627044d1833d0c6a0daa008c0f1229a49a48c792cb01e20044342873f06564d02008d0bf0022453496580f10b9204d44be865d027a148c22088b30246044c2ec94fb2681048e45984ff024504f641f89ec826b01ec4f640f38b0e3f4424d8fbe818f31f46ec404987d24ad405a403b97d204d4079400d8076012404b804504aa031c0468049002200340058e39030e4a1424a8ddb1a49031e344803b83e6010409e822b008a00ec007800d1a3a0a4c72281f7018d07ce020813d008a00ec1288255001a091c2ff8c4103e5091e020813d0456011401d8251011a14bc0b6424197f61fb209ecb33008a00ec128808d00820124007800b021639140b68685169a1d7c03d85d904b900ee01d8049008202344ae875e8077010411585db0b8a004401c803b008208ac2e2808d0092011494a824d027a18e43af413d808200e40228673251604f40bc8bd0827b01042e2822b252a00e4046800b04824d0409e420988e20ab410841b3921613520b6c9f70336269c7884167925628341428a0e82b30b644bd86f4828f0b6c13181c0823b06dc5ee40c78b561f82046c04100920114008800d001638e40b38147011a4d941c181cf018e025c32c80cd0a1204720a3c0450092059c0ac816d028d059e0b38e5a82db0c1c020822b03ee19cc72d8011001a002c71c92fd0322012402280c72616141c537871d0add05660c88041009201143fb937307060d0c06380971cc207c20a3c041009201140a3937326ca0e0c0e780c7012e188c21d4147802200340058e3903650236008800d001638e40d98049008a02340ac8187028e0b620acc191008a0562046c191008a02340acc2551bc20932046c00d009201140c38147018e1bd40468e4c828f012404b8247041102360bc816d0b0a08940a38263011a07020a3c04504120942046c22502f205b42c2800f0016051c0468158841308240228e990499082600580410456176c1049169008a09342f48191009211aca1081871cae035218bc23f06ad0c3e38e85e9064a06ea17bc9c31daa12dc84142f585ea00f401a8e4685eb34f47a342e387a6179c30f42d987d20352160c67311750aa632e88b306490a761af8acf088a25c2143c533250909d634482e0846301cc49341e182c2507c15b82a11e29077e32381910ccd077609e81dd06ee3eaa0eec1dd0d123f3a0eecf0b027a39520d6c06508f104f60d686892596517c7d581ad2596) (ReplayFast.packedGroup 6 0x2de072816e816b49840ee80b7012602d205bcf4703ba409c10c82f504ae418c16780b703ce1d643b2839d03aa3dfa05bc5bd0b82053a058c02302a21b7c08080b102a205ac0d380b7045605bc02a8ddf022e303c11f41178e7e045ca83416f9ba20ef4831416b80464f040d28415199d058e15c907682a302e40e3414fa0ee00e483a404180820b920a4c33d133904a60df8a4511d606fc54941278092281a082c105024e0fcc1e18db6820b03ec02889e0820704140814127878634c2082c0fb020a51dc85284c1140d041607d80511fea278459a8a07020a48549c18466820b03ec0288a0713c22cd421181050e3a18442364105940e150401c807b00a903ee1ff83890092041407d8466820b0e245ff85f90cfa01241ff938301f7106c50340ef825605aa073c0f1138903860ee81212615036e210944c81431a2405040c38bce1a1434481e30c060382059c61d0186117c0b740a180f20524018409192ee4444048407982ee00e403c40978b8e521204ac509000101e66de809501e236cc20383f11b7601e46db40959b7236f434c840107fa36ec95d8db280f3124c0788d8d01aa3424698935f012a058c192405d80ba09ca036c6fb0405010600d82e6804b27940208079156e00940fd897f00de0644582806d24ce1e643c887490f16140c28587dd15fa2c0c09281d303222c1402088f50e3a19c49db9487286e2a3c2338b010c52223c1748c19153d01e6809924f160501b6020809712fd01064f28887156e064458292670f321f242858b0300d601e438e9505086250dc21b84f6804b25fc13f830100d600945818455108a02ca012c97f00da0c0413f820b03924664582870f06da1e643a4878f01422bc4012819d0186049406d843701ce384402040dba3322c140e994df0b0642b4580853307924682012c30112fe09fc8cc8b0500d601b42288024816706445824041808225fa050c27f039201b488f843f00d50106180827f23322c14051806d00d60104580833d01410106035806d041620cc1e6855300820e4c05940a183921c3c1b687990f1e14fc34891db080a0fe49488024812f114403540938126025c8d580930d0e0be2049c0a102a20c2404940a18072024c07783448127024c0508e111df607647088efb01421c6417c40a1a8ba0d6c21289a901261a240a883050216109414a8ccb01261a2404b85c506960e541574093812e1c4407881c680d700040358d2523322b64050896900de2b5c22e80db154a024c46d80d5097a0bf43ea8025158e030c281812515a218a41ab82e3064901ae692919915b2074c050896900de1c7406d8aa503922b5c22e871311b20354176802506da2efc36d806b097a06740cf87950f321d3c3c7949d286e053c2998ad30252049c07d808881432b5c0508443158e10c469240a18142036c25e91991a49028606d8aa50002071403c80a115ad036e049809f27722b5204fc50b0001024e6928a1d01aa03940008c67154a024c4b4810500f22b5c563861d08861dda049cc67154a2b5c180884902a62efc09281e90f962b1a002c6850009020e38f81ba80ab10ac0ca404980920154049804900462f3c45f809f0f96036c011808304aa094477a90dd12f2006402d81730b56180c72280c082e7094412a8321061d036e0498023117e2f3c04f87cb04a243742ff93e2813f0944233809f016b068406a409f88ce073c0ee4093809200e40ff822901261714011919903a6332ca10851b252a25e42fb824d0e3a527437d8187052e0302049c04900ab008c06d4049812608a402a8049004620a401c824b0569024e0ff805580aa03941148e5a8103008c86e405580aa17a40724055917e0124011808100aa093a040c2b30c9e0774024803f0046024c04087252796068a049c0230092024c01f82b30c9e07741108bcf04520b0404f8b31032e064c1f2409f804605ca024c22105662f3c072822700920fac1288b8f013e18143e593e2809303948ce804901ca08a411380b50132014466540b580460acc3278ed103b9012607280390bd20acc1148221004600645e78049016a1c5c2fc81ba83ff2f3c04b81fe8443008c9a080d5056607720ffcabb1996516c01c87170cde1a320fdc1fb145e14244cd41fba50e4e220f6c00b002a07fc45d41d18b3616ac2fc884c839f2e3c14e41bf927a292c13c895683432e3c1284199811a48320cbc1dd012203520c7c5ab051e090a0c6c18d08b611744f9418d924a1164491417b8d3e1a8c465404180821a84040405b8d42491201acf5f02f6399401a802307a206345e78c632106079c1da876121121e9402d897b2122362492282f6831b425c1df8bcf210505ee011941100b642245e783b52105032e29f8772818309dc06082b90195057e0c8805780ae0a1c0df40f382f6450202bc53301e61c84079853300ae057c0e88903031a01140c18370831b0d240cc40f3a50e06342a280f3142a1c3c49a8937106a28e41428d031bf652520c6d28717a505ee0e8815f033201140c740f3831a2f4c0c6805703da14cc2a280f302be05ea079c329147220d4444815f039e02e474f89dd247e266450a82db01e60e0c500418d8a66312a0bdc335084d051e0a38694816736d40c64045817201140c2928508d9011677a8045030604ec059918f10d102ce0598632808b1a2402292a90266)) (q (ReplayFast.packedGroup 6 0x1104772854500ae024611681f51ec500f63458349016a06440c4833505da09141a18307012210dc01e91690ba100f606a812903fe07540ec86930a1204dc14581d7250e084c0e78545107600ac8d987f1007902461a480b501aa06440c4804502fa160c04881ff039e1514344862b1dc902460be81890b06091405a80d522d2024c1128099231e024205ac189250a010e05a8100803f02d402140198032007a129c0b506a504a605a812881c302d407041d180320742041c0190105093605a8438812302d4048405b816a016a0bdc01902f5063605a818c82cf02d40b34231816a08c2125c0190551044e00c8112849302d44144085816a0212123c0191ce9090e00c86dc837b02d40de423d80320eea107c0b5041d08ee05a829c846702d449c422d816a128a110c0191c1d087605a83e4842702d42cc420d816a3552075c01901d5080e05a8e9283ff02d452c40d78032035a0fac0b51a1507be00c856083d702d43a241e38032232a0f0c0191181076e05a872483b302d44a841d7816a4bf20eac0b52615073e05a8a6e838f006445941c180320d3a0dfc019112d06ee05a891c835b02d449241a5816a24ca0d1c0b51259068605a8952833f02d44ac419d816a245a0cbc0190b69065605a894a832702d44a0418f816a251a0c5c0b5124d05fe05a893082e702d44c0416f816a260a0b5c0b512c5058e05a893482a302d4489414f816a248a0a1c0b5123d04fe05a8914827b02d44a6413b816a252209ac0b51231048e05a895e823f02d4233411b816a11a208bc0b512c9034e05a8920803302d400c407f9f4a3c2410e8d90807b294c52b4015807a1abc25c807e8027046c00980f11b81004e6c7811b022e00541278117071604ec0698dcb0d12171c3428603042617640098a4f0589034e08d8117002a37246b2838b023e36c434586830426034c2598dc5055a0fc46d08535035a08346bd411f807a0e2c08d811f180e1d843d2821309664b0c9cb8dc4802b0e2c8d1801501260924233846d007245a41ab872500aa084a08bcd650b860e2c08d80151a66095437e8db103ea1d843d281168237046c6e083bf1b8d046e6e3918f0236372419580428237371c8c78d33080a03546c741179a66370400c82130bb2516c01c85e9184a372c07584b3256a08cc6e2408b842234a4161808a82034d0409e40fd802a11b207cc2c90b220bcc53e407f80fe204a07ac04901ea0f0c69c40f5809a37fc07a8e5d0586384a07ac04d1bfe384c34482b71c6d03a61cf85e5022218e40bf84f2808710dc0219341295646ba021c5cd218a508494a80cf0086003c9a0927301260934708822b0e3a03a2067d2cb012600e406040c983c2076c01882bd054e3c4a05cc29710a2343205bcd6704a208ec98d40b5802a02e419540b1811a00da04ec235068605748f1858b0315025e11a8a812879025612f8dd9096e353a02ccb7b078604fa028c67b0199008e55c85071395005600a802308c6033c9f5401d8c1a000200ac1d708c21c74a4e801d0aa6005200ec1d70172016400e802308c24d9409c80f10e3a025c028836512121962028c36500a2332a02cc095110e0bfc011846103ae02e400e80f100b21c7407a86fb293a15046a88364812b007405c8023012a03c40814095803a025c4438461004610dc06a8001012a1c8c5084095812a07ec5308acf0a062b7c04e877b0f9247341cd8011024d027606a826103d607a49ca8a8a812b071406a8b150f2e204404a813513f9025606a89011952296a028c0511ba9007601186df012e075c4438461003a03d41ad830b1e9648ec1be8327027100760eb949d012e221c011809501ea1a241ad86830a3e19343a68017023646c417586d4802b354404e83df22a611dc0e08015003a048a04ad28703ae527404980b908c2008c04a806b01ea03c41ad82711aa20ec204ac1d70172008c04a80c901f9025604980b908c21a2455d80f107c20254479838520f5025e05c81d70046515a03ac60d01110166138809706ad000e03a8003078d01369658004805f00145e7842f04161e8200fc18f047a0a62002c1dd00b2001400f8dd1016a095c2ec88a1075608d42f585b70b3a171c83b8f47043600bc3ac87650ce202c4a6283ad1efe01340f782c7053603e2058c00503ba016400f8dd10bb202d42f58f47043607ec2e290750b8e02c42cb84e10322050c49c404f801a0792002c005204e089405a80590bb21f2c90a826f114208d47bf80b71ba2013c12b820b03ba024c34491211e8e00bc3ac876503de0b1c83b944d256e03e61568ff6800b02d407c916900b23d1c2ec80b1003218a411c800502c503e602c82ed298a016405a822b016f0cb49b540b5816a3d1c15c82b705620a7c83b8ecf20a23fdc1a1913e816b02d481380b103ba0c2498585090a161a2c97e90f514dd02d68138059003e4e1c71280b500b2007c6e880b100de142c4948934816b01649c38f7f1e8e077400f8dd101261a2489080f91c8e077402c801f270e38947bf80b1131a2de412c8f97048a468a02cc2cf016e409c0b780b500b23d1c15b82b9053e3b3c83b8ff7001a1f8c3e940b7845205ba05ac0b7016a3d1c12b9063016204048138117007e25e41138313048a0ac48284117877a3742080c20b20c6077404990750b7a3bd46e8802f0eb21d941ce82251efd) (ReplayFast.packedGroup 6 0x64494389e700160004013838d1b21012e927819101ca025c05d804b1a6e005205dd287032202ea04bd2870322025c05dca310a12267204bc2ed249e002c0c8804b012e27d44e5818b0e262efc42481c9144a277c16b89ac812f0644943924f0176025c2848ab8817714240b9409783224a1c005804b012603ec17680e501be10dc284802500d61b6c0138b50809701c41184033804e1252005d24f009606440ff81d3012202ec00592870e3a52744948097286e062406a803301cd002e0ff823303a6031404b855d21ea08f48fd86f100160d72062c1ff02c20d8c19b8031019e041205dc091250a061c0c28254812f025c142818b025605ca04bc9f502560092025c1d3012e012ca4e409781aa064408b8ac503fe08cc55892850a66154c55f80c505222a0c3e281f70fbe025c8e88104809706440ff82330f9607e48b482370c5203640e98553006642b408381c1001a02ec06b80f10446012a062c191139604dc1aa8ac5022e035422b81c303fe08cc558861b018a4a142998553157e0a441e587c50a2a1f040ab81050686025c11a81ab01a2478c0fc804f1c9e028c207824e81bf077431580df28be07741dc89b50b921a24a43934f034e464418390bf00164ab4a8390ef05c1037ea2f8011804e0042058c3c5002901e630680fa80674c8c019402780a602c496380f103ba10148c78df11c0e0adc03c8689004d02c607881dd080a10048c78e22804f0b0c013408b811635141e18d2881173bd441c4053812203ea013c0491b3a33b45e78839012603ec07881dd004e463c71340279072024c7888b8902d20b846ce80df080a4194105808b004e014c186831b016104061088cab071e04043d185951005041654a819f050a2a82050c0a1139504062dd90e31025001e0968873054a001a07dc0491b360f0c7e083c501e2077207cc1a300e604d207acd61002501e603c80d51c3901e607c807901e20f1407a40f99c6203e4024810481f303ec9cd94770982049a03ccbcf0029007e1618030802b007c6dc801501e236ca00fc177002a36cc00f8dbd086e100434c8dbb257606146df80310586358a00ac015012236f200ac0f91ac6005400982bf00f100566b181011b7609146c3801500f301e46df410181f2061408040f9871603e2080c079021d03e63048c0b02ed03ce77980a7250e03be284806a81db14240ea40eb860e096a05ac1f5016900562038014816709f405940798d1201e2071c55301e500d601a8dec80d3114c03440d78ce2038a067c09302b503362e3824a817b1a1408940b1a1d23e12057c1f700c5028630689c88133093411d409180ae00e4048809325160d5c337945b00920154067886280b3066c02c40918122026414b864b27e2024c94580568133026404881150126015c00790c5021243bc01c80291ca63d9c07c409980ae0e1c04890ef0142003c8628119002e024c04c812681430424048809304560bfa04cd5072559024602b80930ce600e49454085814a433415d8e7080cb0034099405781fa024c0288049045618ac024804300a2179c0498039184a03ac2e28ccb256a146c94a805703a20f6c85680d700ca18e433884e10162038202bc093007218ac02494c500ae1cfa036c62922d5017e12982fd05e604f202bc441023601341c5886880a300bc02140378c76013a017c02f18ce076a017c037012600bc6338091013208dc3418051011a011412a830b00ae06fc0f0827280a300bc633809100a200dc0498099010a0644119806d00be06040ba8147006e024c0178c6701220644119808500da017c34180490126026411b80bd0616015c71f8220813305542378050810b319c01b809306860212048c689006d01b6a0e833b067a059c14181a080c3190c352819680bf36a406684db010a1132028c4df00a1015e18581eb032208cc04980cd01de02340cc804502aa04cc08e83d704a900be0179287229900be01b802f060a015c0fd80b5006e00bc182850b03d5015e4da8037005e0c1404881eb2476015a017c037071626d4057926100da017c220802e80bf01b401b80af0d121a2c4da838b0126017c18591e523460dbc0268061007a0942030c061267901b601b80af0b120c2a02bc50100ad017e21b8a1a80a70a4c14a8017264d00de01b80530e3e44340d4826f0df2017c61240618c7a099c27d405380a600dc04b87cb184a09ac13781b1035206dc34e82ff01ca07ac0858139140e140c14a8a17231e015c10381a480a7064401b85c70216083c33381b703c22f8407280a103d500de72d89f90bb6516c029825100c202340368037002e026201bc5db006e52d4027810080db30949aa406180a645a4036820280a704a42ed945b046e08d41328263048a058c3d080610182014c87e82950c3207b40c0815909ba33d407641638252098c1328239046e176c2ce866d03de4a2c11981eb00c2030407780cd09060c44991820301e242b2030c08d04e605e4030855a8253176ca2d91a3010a18ec12782cb02473bf415a885d1d9219b404681ed03c9040633986d880db1c741e98c2500da09aa076c323019902d68608162813330944df405780ae048c140816e80af09fc1418abc806f09a413682010dfe00da01ec349016a06440c4804502fa00f40ed824522d2026434480568133076c8b480ed0ba1015e11980d50b06))) (q (q (ReplayFast.packedGroup 6 0x1aa000c001249e00bc194804a8003000401181c5003a00bc01092870016009c01280ee804f008c19e800b80160072012c1fb02be115c03a402180020074943850902fd00761948001004607140c881fb213e057c00e88351476340c05a8088803b008c17e883721f608ca000cc67032207ac0118149003a07244ce81fb02e200040af845701110046633802100222682010c0250022319c1684011802200840e68459004e0104a6787f90f360cf493391c50039010601380210a8a027a013c021032201b2010c02114be00840538025a50e009a010c021031e4a1c0928509003900860088285008600840088457050a07249438125067a02aa010c191001629d2008c011032229da008c9ab00de00441a180410d264a1c0928657291a151c530401180de4a1c092806f0d5604ec0e48361004a004438e8047060e290c01080570cae1e4c406943714c2032c538404793561aac1b0805705fa011c7d1406f94e6142c4d5406d8a1626b2028c30724b50106020924f0082291452591990e3a4a1c526899f024a0cf493386570f2620349359437148d0106524850b133d009e2848124804b082c012924f00a10096008802f004600940e4805100e2002c072870f01be10dc0138a6100020c040a9855f1ae61b6c0f480bf001e142430585f11955009e02880e5002200940389199005e009c7088d9101f60e3420381250aba3662012c02f032604ec0219199004a0652008c0111402466450281fb005e27f4012c60d012d00462bb8050801f01045e7800f0d120042007c06d179e0e2c03780f1001e0094058818d05fa5112007c06f184a0f4c96580c10e3a42fc37d800f145501be341868b01264b2c5e7918f01e201cc18380791a3a01ba03cd385078a4cf2039c0f125962f3c4da94bf193a06d4039821680df172403740738b92518458c821480df2c64149406d80824b2c0368689061235dc8d1802f02163a92036c0410b922f3c036822b00dd01b60208bcf045622140284011845600bc008404180820e7c1d492cb00da030415a80732a0e435c0d381b70cf20442039c06d25960ea406080410ca202e42e483a900da01041cf807b0e3e0d5c1ee81f70086075428581ce80db01041cf94c50b920f741d4823f0482435c32384c7038e506c0bd8324808303c41d485db25962f3c039806d008202f4216809903ba04842e483dd03ee0ea472d81d4808301b42e483dd03ee01cc01c92cb07522f3c03c8c9d01061be433f8191179e17240668d5b00821cd414f82b703aa05346a4407987520042036c07300f2028437c85c900da033496f40a18072020e8c780f680f301cc01c85db01fd01ce1d48c25259603045e785c907ba01cc27080eb00fa0384945862a80e70ea461285db00e610cc04c407387520e2c012406f9576020a034c093223a011468e405794ee0cf452b403580e201cc00e402b806a355c1618d70804b013439f4023805602ec01280f3017600ac0c88079004500ae01580bb018a072c0c88715005e03cc10685390af61fcc40880571392028431840578a1602ea015c02f032202ec10680f3018a072c38a8069019e00ac2a280571392028435491090dca26848a185171375015e05d80f3018a033c2a28069005e064403780570aae1c5485d80a30065033e0c890f1017503160c880c4804b009428389c8818b03cc08b816b00f300bc037805700f102ee037819115862b04017805700f203ca037c06f00d201c407c40979c2203ea037c06f01e60e3401791991c224a1c0dc80fa80df01bc017802701e501be072802f1b2101a60d18991038607ec5088097142a064450c806f141a1a4c5fa8068812f4a1c04b406f80de025e5098509132101be01781fb14224a1c02b834700f22862035c2b702c1007600e871f24fa007609a8191031601ac00e818d029e0cf43fd800080d700740a78c67026a06340c8818b067a07ac0ea806b10760002035c05f009202ba00ed24f012e02ec8cc818b026a0cf4035806f003a195c4d780d30a7a0d9c176925b00bd02ee8cc818b026a0cf40ea81eb135e034c94381bb00de007429e8657033a1dcc412878b21ee4edc09f406ba332062c349819d0d22034c035806f012f4a1c0dd406b8682038a00ec1ad003a195c0a1871d00de0674349806b035a1c2c35a882f0f1e213ca1b80d280df01bc1a182350122093a037c06b035a05440ea861d00de00042a3809701a6113c40740978686154c7d9406f835a054430e81d5029e084c354800080d70cf409a4053809208aa025c0fd03b9011e07681d680174a1c0c880470016279c03781728017002c029800b008e019c06f9287249e074c0c8860900960bb428489f51396062c5df89df0002009c05d8045001a214c20f822e8097012c927819100d614244fa89cb03161f0c5df879503e6277c3c289ad22d21f2c3148d4703d2035c4dc82d313dd01ae304804700ce012c927819100d6272c17789b90ce605040c8818b249e272c0e489f5250e002c0e980af135a07cc8cf833513761b5c0ae81312436091c9f1406ba49e064403782fd022d011e04b8049008e00542849287249e064417e8ab8808f002c024804b04164a1c04980fb008e364405d80450d1234b4205915900d502ee344808a808f002c01380471abe34b42de8563021a139c6ca8d8526460e4c1e640978092) (ReplayFast.packedGroup 5 0x12400d829f00060f0c6c58d2f01a9000e0248c61000a00346d18ffd1c56144ca3d80030ec1006e00780050092006c50381f1047d000e3a0873b1fb638ac0a680dd000500360028f9d053e3e92005c009001e00341e1800b000a0a247ed4009800a0124004800f0d1212941e180f4801300f4049800f0d12001402480091afa0f0c002849080130024105800f0d12008c04680050092009475083a7011e125c95480c6804b024c00780090d12008c01380d50786001401285130152101415683bd009a41c42609066804f1a240078005004e00a4203840b1c2900a600284bf081a0092013c00f0416024c004868900460b6437a808d18c6012463081e70ec21d0400283c3004a0f1c1de93390bb2106ca718273010e2e5a012c0050a09008e0028049003b24341e18cb2801300f40118093000a1a2400e8653005a0ab40048df28047001413a40138092004c1588014802f00140248058801b002c0028049002a0adc6a4400b853e0aac0184005801e002c344800b000a003402286fc801b012400b400b801a0014048800b0c76093c11a8023003f048c2cf400b800a02440068049045607e40fb801f0fa64fc40058028803f00dc15a400d801a007c0498005008a095200fc00d000a01243448017836a21541e18012801b001400b800500920dc41158091001a04542888254802f00bc011859e801b0124005802b003d001600b8005001a48f40c1809c802f005c0068091007a02da00bc005001a4f5c8598049021605e432c400d800a0244006868918c60b5400b8049005e03ec0c18187000231840198ddb18ca08443578100801b005c002800d241a02440c38155004606ca00bc005030e005c344811500d223a40324017800a05e4024807d012208ac0a082dd009e026c0aa4005800a1a2400280231cb6005a011c049000211ec0d74017800a191c0c88091009208ac2e388fd03c619fc34280c30bfa005c91181f902ca090a00bc0050322191c0f186850cfe17f447e84970416005c048801f0a6a062419882b70ed5007e024802503aa3a3c15b8fa4802f012400280910046007c0008e411a3a094410f847b002e4acc4c585c70ce9007e00f800480470124002801f0046000417d802700570f0c00a401f8122064432388fd01860942002c005007a012408783c3003d009689680150296353a010c0490049001600280210126022c017820b0786012404a802b011e10f2002c0211a8a00bc1848d45005e089404982511216136c7b381d70f9606f408f8004804f012403f80258436086400a401f814a007c8664021809220e406a80a50205002600480d4803b0b0c1d7400b8562)) (q (ReplayFast.packedGroup 4 0x179c3398141006a22fc01e8055266e09041ab805103be018406640358bd2179c0318387010200d201bc037045600f401c94e4807b003c00d403980aa09040a280391216541a01cc241006e08ac0fe933700aa19cc04885e904a2060c01c81df01d2014435280cc8073003c042810f078203f439f40378bd2179c03383870102089c01a805f136e02cc2b8403581221f8c3f6803f00320942012c31700a9005600a82fd1e3500564e582ef1371004e00a83c30025000606a8001004a02b47978d74802304bc008401f803e0042019c0eb002100c605780108033095c00c402d85960042015c257043900a66a38010804f228400840018002123a012c0010a4d008e1818010804300049c5401b80024dea00bd2230021004e0008f28801b08e4008400b846e0042003c0011abd00160fb80108007000407e848e800302440018001000e000c00280490042087c4fc816c800f000c000800701aa0014024821b00161a240228d7d074e003c2058ea0800f004c002800b0d12001c00690cb0bb60114001801700ba081200bc25104c609ca009c0030001003600280490411002e344800500920b8410d858e801300d400040038012003c00180130786002c1528efe801700147f582b11fb5000e005820b00120124115800f002e00e40c1800f000a) (q (ReplayFast.packedGroup 3 0x8a402286fd000213a400e40018d161a0c007809300022ca2002c003060e003c114868b0d12008400d8c7b017243bc06d83ec8007000c00780490025000e001800500461c7c02988bf007a015411f807a800b000c166833f00a622fc01e805524b65392001c003000a0244127800d03c6002c0088255003e00b4323822b04920322002c0030122093c31d80490bd2179c115803d00aa53941208c0f0031000e00a80050006014c45f80250079000e048800f00a622fc01e8027048a000c01d40058bd2001400b8029006200cc33987ed00b601dc9458202802b00dc8cc8091006a00ac4db801501f6183401d40358bd2) (ReplayFast.packedGroup 0 0x4017800901ca001a000c003060e0014344800f044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29063 : (runProg 6 (evenMask 217) (s29063,get4 s29063 0) p29063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7598,(R u1 Z4 1)⟩,⟨Z964,Z5218,Z964,Z964⟩,⟨Z1938,(R Z6218 u82 82),Z1938,Z1938⟩,⟨(R u113 Z2743 113),Z6895,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4194,Z7765,(R (R Z191 u76 76) u100 100)⟩,⟨Z1200,(R Z5605 u120 120),Z1200,Z1200⟩,⟨Z2113,Z6455,Z2113,Z2113⟩,⟨(R u124 Z3101 124),Z7071,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4692,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1411,(R Z5844 u120 120),Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6638,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3258 127),(R Z7193 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4888,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6087,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u108 108),Z6775,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3572,(R Z7400 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7642,(R u65 Z30 65)⟩,⟨(R Z995 u52 52),(R Z5281 u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2009,(R Z6295 u88 88),Z2009,Z2009⟩,⟨(R u127 Z2846 127),(R Z6951 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨(R u26 Z1291 26),(R Z5706 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2141,Z6500,Z2141,Z2141⟩,⟨(R u127 Z3163 127),Z7100,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4746 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R Z5963 u82 82),Z1482,Z1482⟩,⟨Z2329,Z6699,Z2329,Z2329⟩,⟨(R u127 Z3300 127),(R Z7223 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4955 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1785,Z6118,Z1785,Z1785⟩,⟨(R u113 Z2529 113),Z6807,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3635,(R Z7500 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,Z7671,(R u65 Z63 65)⟩,⟨Z1063,(R Z5434 u102 102),Z1063,Z1063⟩,⟨(R u36 Z2035 36),(R Z6362 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),Z6986,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4502 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1307 26),(R Z5747 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2167,Z6543,Z2167,Z2167⟩,⟨Z3212,Z7121,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),(R Z4804 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u78 Z1529 78),Z6003,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2359,(R Z6731 u82 82),Z2359,Z2359⟩,⟨Z3378,(R Z7247 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5003 u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1831 36),Z6147,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2550 49),Z6829,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3672,(R Z7529 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4054 u76 76),Z7733,(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5478 u102 102) u120 120),Z1154,Z1154⟩,⟨Z2065,Z6402,Z2065,Z2065⟩,⟨(R u124 Z3002 124),Z7032,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z369,(R Z4608 u102 102),Z369,Z369⟩,⟨Z1387,(R Z5806 u102 102),Z1387,Z1387⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨(R u63 Z3234 63),Z7150,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4855,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z6047 u88 88),Z1606,Z1606⟩,⟨(R u78 Z2393 78),(R Z6751 u82 82),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3495,(R Z7307 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5036 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6188 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6861,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,Z7571,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,Z7605,(R u1 Z18 1)⟩,⟨Z969,(R Z5238 u102 102),Z969,Z969⟩,⟨Z1942,(R Z6227 u82 82),Z1942,Z1942⟩,⟨Z2753,(R Z6904 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z4238,Z7796,(R u1 Z200 1)⟩,⟨Z1235,(R Z5621 u102 102),Z1235,Z1235⟩,⟨Z2125,Z6460,Z2125,Z2125⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7082 u88 88),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨Z406,(R Z4710 u120 120),Z406,Z406⟩,⟨(R u124 Z1438 124),Z5856,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6647,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3263 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4898 u120 120),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),Z6792,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7646,Z35⟩,⟨(R u116 Z1016 116),(R Z5289 u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2019,Z6314,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6959,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4422,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u26 Z1295 26),(R Z5720 u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2145,Z6507,Z2145,Z2145⟩,⟨Z3175,Z7107,Z3175,Z3175⟩⟩,⟨⟨(R u26 Z473 26),Z4769,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1493,Z5978,Z1493,Z1493⟩,⟨Z2342,Z6713,Z2342,Z2342⟩,⟨Z3321,(R Z7228 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4962 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z6124,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2533 113),Z6812,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3642,(R Z7504 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u102 102),Z7683,(R u65 Z70 65)⟩,⟨(R u86 Z1112 86),Z5450,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2039,(R Z6371 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6995,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4528,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z5790 u102 102),Z1343,Z1343⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨Z3218,Z7127,Z3218,Z3218⟩⟩,⟨⟨(R u44 Z580 44),(R Z4810 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z6023,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2369,Z6735,Z2369,Z2369⟩,⟨Z3397,(R Z7251 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5009 u76 76) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z6163,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6837,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3686,(R Z7542 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z147,(R Z4080 u76 76),Z7741,Z147⟩,⟨(R Z1176 u88 88),Z5490,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6411,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3018,(R (R Z7039 u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4634,Z377,Z377⟩,⟨Z1392,(R Z5813 u102 102),Z1392,Z1392⟩,⟨Z2229,Z6602,Z2229,Z2229⟩,⟨(R u63 Z3244 63),Z7159,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4869 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,Z6058,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3505,(R Z7313 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z917,(R Z5042 u76 76),Z917,Z917⟩,⟨Z1926,(R Z6194 u82 82),Z1926,Z1926⟩,⟨(R u124 (R u116 Z2688 116) 124),Z6879,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3746,Z7577,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7612,(R u65 Z22 65)⟩,⟨Z973,(R Z5259 u102 102),Z973,Z973⟩,⟨Z1977,Z6242,Z1977,Z1977⟩,⟨(R Z2778 u22 22),(R Z6909 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z4322,Z7817,(R u65 Z225 65)⟩,⟨Z1280,(R Z5654 u102 102),Z1280,Z1280⟩,⟨Z2133,Z6478,Z2133,Z2133⟩,⟨(R u63 Z3127 63),(R Z7088 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4734 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,Z5865,Z1464,Z1464⟩,⟨Z2300,Z6660,Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4926 u76 76),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6103 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),(R Z6796 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3614,Z7425,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7652,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z5297,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,Z6334,Z2027,Z2027⟩,⟨(R Z2882 u52 52),Z6972,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u86 Z276 86),Z4454,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1299 26),Z5731,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2149 44),Z6531,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3197,Z7111,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z503 78),Z4777,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1497,Z5986,Z1497,Z1497⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3327,(R Z7232 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4982 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6132,Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6818,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3649,(R Z7512 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,Z7690,(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5457,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u36 Z2043 36),(R Z6379 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2958 113),Z7009,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4540,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5796 u102 102),Z1364,Z1364⟩,⟨Z2181,Z6566,Z2181,Z2181⟩,⟨Z3222,Z7131,Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4835 u120 120),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6028,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,Z6739,Z2377,Z2377⟩,⟨Z3437,(R Z7258 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z5023 u76 76) u102 102),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1894,(R Z6172 u82 82),Z1894,Z1894⟩,⟨Z2594,Z6841,Z2594,Z2594⟩,⟨Z3701,(R Z7553 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4088 u76 76) u102 102),Z7747,(R u36 Z160 36)⟩,⟨Z1181,(R Z5500 u120 120),Z1181,Z1181⟩,⟨Z2084,Z6423,Z2084,Z2084⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7043 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z383,Z4658,Z383,Z383⟩,⟨(R u26 Z1396 26),(R Z5820 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2237 u108 108),Z6614,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),Z7172,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4873 u102 102) u120 120),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1653 u88 88),Z6067,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6762 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3521,Z7321,Z3521,Z3521⟩⟩,⟨⟨Z939,(R Z5050 u76 76),Z939,Z939⟩,⟨Z1930,(R Z6199 u82 82),Z1930,Z1930⟩,⟨(R u49 Z2707 49),(R Z6887 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3760,Z7587,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,Z7629,(R u65 Z26 65)⟩,⟨Z981,Z5267,Z981,Z981⟩,⟨Z2003,Z6280,Z2003,Z2003⟩,⟨Z2806,Z6919,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z4342,Z7839,(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),(R Z5676 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2137 44),Z6494,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3152 127),Z7096,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4740 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨Z2318,Z6694,Z2318,Z2318⟩,⟨(R u127 Z3293 127),(R Z7218 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4933 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),Z6110,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2525 113),(R Z6802 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3618,(R Z7489 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3974 u76 76),Z7663,(R u1 Z43 1)⟩,⟨(R u86 Z1053 86),(R Z5307 u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2031 36),(R Z6350 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2912,Z6978,Z2912,Z2912⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4472,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u26 Z1303 26),Z5737,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2153,Z6538,Z2153,Z2153⟩,⟨Z3201,Z7117,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),Z4783,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z5992,Z1504,Z1504⟩,⟨Z2351,Z6724,Z2351,Z2351⟩,⟨Z3352,(R Z7238 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R Z4990 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6139,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2546 49),Z6822,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3665,(R Z7523 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,Z7698,(R u65 Z117 65)⟩,⟨Z1130,Z5463,Z1130,Z1130⟩,⟨(R u36 Z2047 36),(R Z6388 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2986 u60 60),Z7018,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4593 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5801 u102 102),Z1371,Z1371⟩,⟨(R Z2185 u108 108),Z6571,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3226,Z7137,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4848,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u78 Z2384 78),Z6747,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3488,(R Z7276 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5028 u76 76) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,(R (R Z6179 u82 82) u88 88),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6847,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3726,Z7567,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z179,(R Z4106 u76 76),Z7755,Z179⟩,⟨Z1190,(R Z5589 u102 102),Z1190,Z1190⟩,⟨Z2108,Z6446,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7052 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z394,Z4678,Z394,Z394⟩,⟨Z1402,Z5838,Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z6623,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3254 127),(R Z7181 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4880 u120 120),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1657 u88 88),Z6075,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u44 Z2465 44),Z6767,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3538,Z7333,Z3538,Z3538⟩⟩,⟨⟨Z949,Z5210,Z949,Z949⟩,⟨Z1934,(R Z6207 u82 82),Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6891,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3764,Z7591,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7599,(R u1 Z8 1)⟩,⟨Z965,(R Z5219 u120 120),Z965,Z965⟩,⟨Z1939,(R Z6219 u82 82),Z1939,Z1939⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4206,Z7768,(R (R Z192 u76 76) u100 100)⟩,⟨Z1201,Z5607,Z1201,Z1201⟩,⟨Z2115,Z6456,Z2115,Z2115⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7073,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4694,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1425,(R Z5847 u120 120),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6639,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3259 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4891 u120 120),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u108 108),Z6778,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3574,(R Z7404 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7643,(R u65 Z31 65)⟩,⟨Z1004,(R (R Z5282 u102 102) u120 120),Z1004,Z1004⟩,⟨Z2010,Z6302,Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R Z6955 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,(R Z4358 u120 120),Z247,Z247⟩,⟨(R u26 Z1292 26),(R Z5717 u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2142,Z6502,Z2142,Z2142⟩,⟨(R u127 Z3164 127),Z7101,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R Z4747 u76 76),Z455,Z455⟩,⟨Z1490,(R Z5964 u82 82),Z1490,Z1490⟩,⟨Z2330,Z6700,Z2330,Z2330⟩,⟨Z3317,(R Z7225 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4957 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z6119,Z1791,Z1791⟩,⟨(R u113 Z2530 113),Z6808,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,(R Z7501 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,Z7672,(R u65 Z65 65)⟩,⟨Z1075,(R Z5440 u120 120),Z1075,Z1075⟩,⟨(R u36 Z2036 36),(R Z6363 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),Z6992,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4518 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1308 26),Z5749,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2168,Z6544,Z2168,Z2168⟩,⟨Z3213,Z7122,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),Z4806,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6007,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2360,Z6732,Z2360,Z2360⟩,⟨Z3380,(R Z7248 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z763 15),(R Z5005 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6148,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2551 49),Z6830,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3680,(R Z7530 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u76 76),Z7734,(R u65 Z129 65)⟩,⟨Z1167,Z5481,Z1167,Z1167⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6404,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u124 Z3003 124),Z7033,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z372,(R (R Z4610 u102 102) u120 120),Z372,Z372⟩,⟨Z1388,(R Z5807 u102 102),Z1388,Z1388⟩,⟨(R u44 Z2191 44),Z6595,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3235 63),Z7151,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4856 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,Z6050,Z1617,Z1617⟩,⟨(R Z2395 u102 102),(R Z6752 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3496,(R Z7308 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5038 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R Z6190 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6862,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,Z7572,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7606,(R u65 Z19 65)⟩,⟨Z970,Z5240,Z970,Z970⟩,⟨Z1943,(R Z6230 u82 82),Z1943,Z1943⟩,⟨Z2764,(R Z6905 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z4240,Z7799,(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),(R (R Z5622 u102 102) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2128,Z6462,Z2128,Z2128⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7083 u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4712 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5857 u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6648,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3266 63),(R (R Z7208 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4902 u120 120),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u49 Z2509 49),(R Z6793 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3589,Z7413,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7648,(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5292,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2022,Z6315,Z2022,Z2022⟩,⟨(R Z2855 u120 120),Z6961,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4426,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u26 Z1296 26),(R Z5721 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2146,Z6512,Z2146,Z2146⟩,⟨Z3177,Z7108,Z3177,Z3177⟩⟩,⟨⟨(R u26 Z475 26),Z4772,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1494,Z5982,Z1494,Z1494⟩,⟨Z2343,(R Z6714 u82 82),Z2343,Z2343⟩,⟨Z3324,(R Z7229 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4963 u76 76) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z6128,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2534 113),Z6814,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3644,(R Z7505 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4018,Z7684,(R Z87 u82 82)⟩,⟨(R u86 Z1122 86),(R Z5451 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2040,(R Z6372 u88 88),Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6997,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4532,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R Z5791 u102 102),Z1355,Z1355⟩,⟨Z2172,Z6562,Z2172,Z2172⟩,⟨Z3219,Z7128,Z3219,Z3219⟩⟩,⟨⟨(R u44 Z581 44),Z4812,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u86 Z1541 86),Z6025,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2370 u14 14),Z6736,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3399,(R Z7255 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),(R Z5011 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,Z6166,Z1873,Z1873⟩,⟨(R u113 Z2572 113),Z6838,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3688,(R Z7544 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4085 u76 76) u102 102),Z7742,(R u36 Z148 36)⟩,⟨(R Z1177 u88 88),(R Z5491 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6412,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z3037 63),(R Z7040 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z378,(R Z4638 u120 120),Z378,Z378⟩,⟨Z1393,(R (R Z5815 u102 102) u120 120),Z1393,Z1393⟩,⟨Z2230,Z6603,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z7162,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4870 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1630,Z6062,Z1630,Z1630⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6756 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3510,(R Z7316 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z922,(R Z5043 u76 76),Z922,Z922⟩,⟨Z1927,(R Z6195 u82 82),Z1927,Z1927⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6880,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7614,(R u65 Z23 65)⟩,⟨Z975,Z5261,Z975,Z975⟩,⟨Z1978,Z6246,Z1978,Z1978⟩,⟨(R u86 Z2788 86),(R Z6910 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z4326,Z7828,(R u65 Z226 65)⟩,⟨(R Z1282 u90 90),(R Z5660 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,Z6487,Z2134,Z2134⟩,⟨(R u63 Z3128 63),(R Z7093 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4736 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,Z5915,Z1465,Z1465⟩,⟨Z2303,Z6667,Z2303,Z2303⟩,⟨(R u63 Z3273 63),(R Z7215 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4928 u76 76) u102 102),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6104 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),(R Z6797 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3615,Z7433,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7653,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z5299,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,Z6335,Z2028,Z2028⟩,⟨Z2883,Z6973,Z2883,Z2883⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4456,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R u26 Z1300 26),Z5732,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2150 44),Z6532,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3198,Z7112,Z3198,Z3198⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4778,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,Z5988,Z1499,Z1499⟩,⟨Z2348,Z6720,Z2348,Z2348⟩,⟨Z3335,(R Z7234 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),(R Z4984 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1819 36),Z6134,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2538 113),Z6819,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3651,(R Z7518 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,Z7691,(R u1 Z104 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5458,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2044,(R Z6380 u88 88),Z2044,Z2044⟩,⟨Z2961,Z7012,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R Z4542 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5797 u102 102),Z1366,Z1366⟩,⟨Z2182,Z6567,Z2182,Z2182⟩,⟨Z3223,Z7133,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z630 15),Z4838,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u78 Z2378 78),Z6740,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3460,(R Z7264 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5024 u76 76) u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1896,(R Z6174 u82 82),Z1896,Z1896⟩,⟨(R u49 Z2610 49),Z6842,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3703,(R Z7562 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4096 u76 76),Z7750,(R u36 Z161 36)⟩,⟨Z1187,(R Z5503 u120 120),Z1187,Z1187⟩,⟨Z2104,Z6434,Z2104,Z2104⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7044 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z386,Z4660,Z386,Z386⟩,⟨(R u26 Z1397 26),Z5824,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2238 u108 108),Z6615,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4875 u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1654 u88 88),Z6070,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6763 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3524,Z7322,Z3524,Z3524⟩⟩,⟨⟨Z940,(R (R Z5051 u76 76) u120 120),Z940,Z940⟩,⟨Z1931,(R Z6200 u82 82),Z1931,Z1931⟩,⟨(R u49 Z2719 49),Z6888,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3761,Z7588,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,Z7632,(R u65 Z27 65)⟩,⟨Z982,(R Z5277 u102 102),Z982,Z982⟩,⟨Z2004,Z6290,Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z6920,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4348,Z7842,(R u65 Z237 65)⟩,⟨Z1287,(R (R Z5677 u102 102) u120 120),Z1287,Z1287⟩,⟨(R u44 Z2138 44),Z6495,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4742 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z5959,Z1478,Z1478⟩,⟨Z2319,Z6695,Z2319,Z2319⟩,⟨(R u127 Z3294 127),(R Z7219 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4934 u76 76) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z6111,Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R Z6804 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3619,(R Z7490 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,Z7665,(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),Z5309,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2032,(R Z6354 u88 88),Z2032,Z2032⟩,⟨(R u49 Z2920 49),Z6980,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4478 u102 102),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u26 Z1304 26),Z5739,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2154,Z6539,Z2154,Z2154⟩,⟨Z3208,Z7118,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z531 15),Z4800,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1507 26),Z5994,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2353,Z6727,Z2353,Z2353⟩,⟨Z3357,(R Z7240 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4991 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),Z6142,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2547 49),Z6825,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3666,(R Z7524 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u120 120),Z7706,(R u65 Z118 65)⟩,⟨Z1141,(R Z5473 u102 102),Z1141,Z1141⟩,⟨(R u36 Z2048 36),(R Z6394 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u124 Z2992 124),Z7020,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z353,(R Z4594 u102 102),Z353,Z353⟩,⟨Z1375,(R Z5802 u102 102),Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z6574,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3227,Z7144,Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4850 u102 102),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6039,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2386,(R Z6748 u82 82),Z2386,Z2386⟩,⟨Z3489,(R Z7277 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,(R Z6182 u82 82),Z1913,Z1913⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6849,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3729,Z7568,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4108 u76 76),Z7757,(R Z188 u76 76)⟩,⟨Z1191,(R Z5599 u102 102),Z1191,Z1191⟩,⟨Z2109,Z6448,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z7054 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z397,Z4680,Z397,Z397⟩,⟨(R u26 Z1405 26),Z5839,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6624,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3255 127),(R Z7184 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4883,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6076,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,Z6768,Z2478,Z2478⟩,⟨Z3542,Z7342,Z3542,Z3542⟩⟩,⟨⟨Z950,Z5211,Z950,Z950⟩,⟨Z1935,(R Z6210 u82 82),Z1935,Z1935⟩,⟨(R u113 Z2733 113),Z6892,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3765,Z7593,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,Z7601,(R u1 Z9 1)⟩,⟨Z966,Z5221,Z966,Z966⟩,⟨Z1940,(R Z6220 u82 82),Z1940,Z1940⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4210,Z7781,(R (R Z193 u76 76) u100 100)⟩,⟨Z1202,(R Z5618 u102 102),Z1202,Z1202⟩,⟨Z2121,Z6458,Z2121,Z2121⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7076,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4696,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u124 Z1427 124),(R Z5851 u120 120),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6640,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3260 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4894,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6094,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6779 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3575,(R Z7410 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7644,(R u65 Z32 65)⟩,⟨(R u116 Z1005 116),(R Z5284 u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2015,Z6310,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6957 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4360 u120 120),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u26 Z1293 26),(R Z5718 u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2143,Z6503,Z2143,Z2143⟩,⟨(R u127 Z3165 127),Z7105,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R Z4748 u76 76) u120 120),Z459,Z459⟩,⟨Z1491,(R Z5974 u88 88),Z1491,Z1491⟩,⟨Z2338,Z6710,Z2338,Z2338⟩,⟨Z3318,(R Z7226 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4959 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z6809,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,(R Z7502 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,Z7674,(R u65 Z66 65)⟩,⟨(R u86 Z1110 86),Z5443,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2037 36),(R Z6367 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4520 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1311 26),(R Z5751 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2169,Z6547,Z2169,Z2169⟩,⟨Z3214,Z7124,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z4807,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),Z6015,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2362,Z6733,Z2362,Z2362⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),(R Z5006 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6155,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6831,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3682,(R Z7532 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),Z7739,(R u65 Z130 65)⟩,⟨Z1168,Z5488,Z1168,Z1168⟩,⟨(R (R Z2078 u100 100) u102 102),Z6408,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u124 Z3005 124),Z7036,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z375,Z4628,Z375,Z375⟩,⟨Z1389,(R (R Z5808 u102 102) u120 120),Z1389,Z1389⟩,⟨(R u44 Z2197 44),Z6599,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3238 63),Z7154,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4858,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1627,Z6054,Z1627,Z1627⟩,⟨Z2401,(R Z6753 u82 82),Z2401,Z2401⟩,⟨Z3498,(R Z7309 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5039 u76 76) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z6191 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6868,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3742,Z7574,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7608,(R u65 Z20 65)⟩,⟨Z971,Z5247,Z971,Z971⟩,⟨Z1944,(R Z6231 u82 82),Z1944,Z1944⟩,⟨Z2767,(R Z6907 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),(R Z4242 u120 120),Z7801,(R u1 Z213 1)⟩,⟨Z1273,(R Z5624 u102 102),Z1273,Z1273⟩,⟨Z2130,Z6466,Z2130,Z2130⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7084 u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4720,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z5859,Z1447,Z1447⟩,⟨(R (R u44 Z2265 44) u60 60),Z6651,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u63 Z3267 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4922 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u36 Z1723 36),Z6099,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2510 49),(R Z6794 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3591,Z7422,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z7650,(R u1 Z37 1)⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨Z2024,Z6323,Z2024,Z2024⟩,⟨Z2875,Z6967,Z2875,Z2875⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4438,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u26 Z1297 26),(R (R Z5722 u102 102) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2147 44),Z6519,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3185,Z7109,Z3185,Z3185⟩⟩,⟨⟨(R Z481 u14 14),Z4773,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1495,Z5983,Z1495,Z1495⟩,⟨Z2344,(R Z6717 u88 88),Z2344,Z2344⟩,⟨Z3325,(R Z7230 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4965 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z6130,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2535 113),Z6816,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3645,(R Z7510 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4022,Z7687,Z88⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5453,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2041 36),(R Z6374 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2955 113),Z6999,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4536,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R Z5792 u102 102),Z1356,Z1356⟩,⟨Z2179,Z6563,Z2179,Z2179⟩,⟨Z3220,Z7129,Z3220,Z3220⟩⟩,⟨⟨(R u44 Z585 44),Z4827,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u78 Z1542 78),Z6026,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2371 u14 14),Z6737,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3420,(R Z7256 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5021 u76 76) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1892,Z6168,Z1892,Z1892⟩,⟨(R u113 Z2573 113),Z6839,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3697,(R Z7550 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4086 u76 76) u102 102),Z7744,Z158⟩,⟨(R Z1179 u88 88),Z5493,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6415,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7041 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z379,Z4646,Z379,Z379⟩,⟨Z1394,Z5817,Z1394,Z1394⟩,⟨Z2235,Z6604,Z2235,Z2235⟩,⟨(R u127 Z3248 127),Z7168,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4871 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1631,Z6063,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6757 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R Z7319 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z927,(R (R Z5044 u76 76) u120 120),Z927,Z927⟩,⟨Z1928,(R Z6196 u82 82),Z1928,Z1928⟩,⟨Z2700,Z6883,Z2700,Z2700⟩,⟨Z3758,Z7581,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7617,(R u65 Z24 65)⟩,⟨Z976,Z5264,Z976,Z976⟩,⟨Z2001,Z6255,Z2001,Z2001⟩,⟨(R u86 Z2797 86),(R Z6913 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),Z4328,Z7829,(R u65 Z227 65)⟩,⟨(R Z1283 u90 90),Z5662,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,Z6490,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z7094 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4738 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,Z5954,Z1469,Z1469⟩,⟨Z2304,Z6671,Z2304,Z2304⟩,⟨(R u63 Z3274 63),(R Z7216 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4930 u76 76),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6106,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2518 49),(R Z6798 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3616,Z7437,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7659,(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),Z5303,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨(R Z2884 u52 52),Z6974,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4458 u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u26 Z1301 26),Z5734,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2151 44),Z6534,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3199,Z7114,Z3199,Z3199⟩⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨Z2349,Z6721,Z2349,Z2349⟩,⟨Z3341,(R Z7236 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),(R Z4987 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6135,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2540 113),Z6820,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3656,(R Z7521 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,Z7696,(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5460,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2045,(R Z6386 u88 88),Z2045,Z2045⟩,⟨Z2965,Z7014,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4544 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R Z5798 u102 102),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6568,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3224,Z7135,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z632 15),(R Z4840 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2380,Z6741,Z2380,Z2380⟩,⟨Z3465,(R Z7270 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5025 u76 76) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z6175 u82 82),Z1897,Z1897⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6844,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3704,(R Z7563 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z162,(R Z4098 u76 76),Z7752,Z162⟩,⟨Z1188,Z5505,Z1188,Z1188⟩,⟨Z2105,Z6435,Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z7046 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,(R Z4662 u120 120),Z390,Z390⟩,⟨Z1399,Z5828,Z1399,Z1399⟩,⟨(R Z2240 u108 108),Z6616,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),(R Z7176 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z707 78),Z4876,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1655,Z6071,Z1655,Z1655⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6765 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3525,Z7324,Z3525,Z3525⟩⟩,⟨⟨Z941,(R (R Z5055 u76 76) u120 120),Z941,Z941⟩,⟨Z1932,(R Z6202 u82 82),Z1932,Z1932⟩,⟨(R u113 Z2727 113),Z6889,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3762,Z7589,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z7633,(R u65 Z28 65)⟩,⟨Z984,(R Z5278 u102 102),Z984,Z984⟩,⟨Z2006,Z6291,Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R Z6947 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4350,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1289 26),(R Z5679 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2139 44),Z6496,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4744 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,Z5960,Z1479,Z1479⟩,⟨Z2326,Z6696,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7220 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4936 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),(R Z6114 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2527 113),(R Z6805 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3620,(R Z7491 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,Z7666,(R u1 Z45 1)⟩,⟨(R u86 Z1058 86),(R Z5311 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2033,(R Z6355 u88 88),Z2033,Z2033⟩,⟨(R u49 Z2926 49),Z6981,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z4482,Z300,Z300⟩,⟨(R u26 Z1305 26),(R Z5740 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2155,Z6540,Z2155,Z2155⟩,⟨Z3209,Z7119,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z550 79),Z4801,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1513 26),Z5995,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2354,Z6729,Z2354,Z2354⟩,⟨Z3372,(R Z7241 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4993 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6143,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2548 49),Z6827,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3668,(R Z7525 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4040 u120 120),Z7717,(R u65 Z126 65)⟩,⟨Z1142,(R Z5474 u102 102),Z1142,Z1142⟩,⟨(R u36 Z2049 36),(R Z6398 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u124 Z2994 124),Z7021,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z365,(R Z4600 u102 102),Z365,Z365⟩,⟨Z1381,(R Z5803 u102 102),Z1381,Z1381⟩,⟨Z2187,Z6575,Z2187,Z2187⟩,⟨Z3228,Z7146,Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4852,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6043,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u78 Z2387 78),(R Z6749 u82 82),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3491,(R Z7289 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5033 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6184 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),Z6854,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3733,Z7569,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4110 u76 76) u120 120),Z7758,(R (R Z189 u76 76) u100 100)⟩,⟨Z1192,Z5601,Z1192,Z1192⟩,⟨Z2110,Z6452,Z2110,Z2110⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4682 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1406 26),(R Z5840 u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u44 Z2246 44),Z6627,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3256 127),(R Z7189 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4884,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6079,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2494,Z6769,Z2494,Z2494⟩,⟨Z3547,Z7346,Z3547,Z3547⟩⟩,⟨⟨Z951,(R Z5213 u102 102),Z951,Z951⟩,⟨Z1936,(R Z6211 u82 82),Z1936,Z1936⟩,⟨(R u113 Z2738 113),Z6893,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3769,Z7595,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7604,(R u1 Z12 1)⟩,⟨Z967,Z5236,Z967,Z967⟩,⟨Z1941,(R Z6226 u82 82),Z1941,Z1941⟩,⟨Z2750,(R (R Z6903 u82 82) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z194,Z4232,Z7792,Z194⟩,⟨(R Z1205 u22 22),(R Z5620 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2122,Z6459,Z2122,Z2122⟩,⟨(R u124 Z3110 124),Z7081,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4698 u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u124 Z1429 124),(R Z5854 u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u44 Z2255 44),Z6646,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3261 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4895 u120 120),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6095,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,Z6781,Z2504,Z2504⟩,⟨Z3578,Z7411,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7645,(R u65 Z34 65)⟩,⟨(R u116 Z1006 116),Z5288,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2016,Z6311,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6958 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4366,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1294 26),(R Z5719 u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2144,Z6504,Z2144,Z2144⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4750 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1492,(R Z5975 u88 88),Z1492,Z1492⟩,⟨Z2340,Z6711,Z2340,Z2340⟩,⟨Z3320,(R Z7227 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4960 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6122,Z1809,Z1809⟩,⟨(R u113 Z2532 113),Z6811,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,(R Z7503 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,Z7677,(R u65 Z68 65)⟩,⟨(R u86 Z1111 86),Z5449,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2038,(R Z6370 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6994,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4524,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5789 u102 102),Z1341,Z1341⟩,⟨Z2170,Z6555,Z2170,Z2170⟩,⟨Z3217,Z7126,Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),Z4809,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u78 Z1536 78),Z6016,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2365,(R Z6734 u88 88),Z2365,Z2365⟩,⟨Z3395,(R Z7250 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),(R Z5008 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u36 Z1841 36) u52 52),Z6156,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6832,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3684,(R Z7539 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u76 76),Z7740,Z141⟩,⟨Z1171,Z5489,Z1171,Z1171⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6410,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R Z3016 u90 90),(R Z7037 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z376,Z4630,Z376,Z376⟩,⟨Z1390,(R (R Z5811 u102 102) u120 120),Z1390,Z1390⟩,⟨Z2209,Z6600,Z2209,Z2209⟩,⟨(R u63 Z3239 63),Z7157,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4868 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1628,Z6055,Z1628,Z1628⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,(R Z7310 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z887 u22 22),(R Z5041 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1925,(R Z6192 u82 82),Z1925,Z1925⟩,⟨(R u124 (R u116 Z2682 116) 124),Z6873,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3745,Z7576,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7611,(R u65 Z21 65)⟩,⟨Z972,(R Z5255 u120 120),Z972,Z972⟩,⟨Z1948,(R Z6232 u82 82),Z1948,Z1948⟩,⟨(R Z2776 u22 22),(R Z6908 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z4318,Z7813,(R u65 Z221 65)⟩,⟨Z1274,(R Z5635 u120 120),Z1274,Z1274⟩,⟨Z2131,Z6467,Z2131,Z2131⟩,⟨Z3124,(R Z7085 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R Z4726 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5863 u120 120),Z1452,Z1452⟩,⟨Z2295,Z6659,Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4924 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1737,(R Z6102 u82 82),Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R Z6795 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3613,Z7424,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7651,(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R Z5295 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2025,Z6327,Z2025,Z2025⟩,⟨(R Z2880 u52 52),Z6970,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u78 Z275 78),Z4448,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u26 Z1298 26),(R Z5724 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2148 44),Z6530,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3194,Z7110,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z492 78),(R Z4775 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1496,Z5984,Z1496,Z1496⟩,⟨Z2345,Z6718,Z2345,Z2345⟩,⟨Z3326,(R Z7231 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R Z4980 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),Z6131,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2536 113),Z6817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3647,(R Z7511 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,Z7688,(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5455 u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2042 36),(R Z6375 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2956 113),Z7000,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4538,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R (R Z5793 u102 102) u120 120),Z1362,Z1362⟩,⟨Z2180,Z6564,Z2180,Z2180⟩,⟨Z3221,Z7130,Z3221,Z3221⟩⟩,⟨⟨Z586,(R Z4829 u102 102),Z586,Z586⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6027,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2375,Z6738,Z2375,Z2375⟩,⟨Z3434,(R Z7257 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5022 u76 76) u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1893,(R Z6170 u82 82),Z1893,Z1893⟩,⟨(R u113 Z2575 113),Z6840,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3699,(R Z7551 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4087 u76 76) u102 102),Z7746,(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),(R Z5496 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7042 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨(R u26 Z1395 26),Z5819,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2236 u108 108),Z6607,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4872 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1644,Z6064,Z1644,Z1644⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6760 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩,⟨⟨Z938,(R Z5046 u76 76),Z938,Z938⟩,⟨Z1929,(R Z6198 u82 82),Z1929,Z1929⟩,⟨(R u49 Z2706 49),(R Z6884 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3759,Z7584,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,Z7622,(R u65 Z25 65)⟩,⟨Z978,(R Z5265 u120 120),Z978,Z978⟩,⟨Z2002,Z6271,Z2002,Z2002⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6915 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4334 u102 102),Z7832,(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),(R Z5675 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨(R u127 Z3151 127),Z7095,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4739 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z5955,Z1470,Z1470⟩,⟨Z2312,Z6672,Z2312,Z2312⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7217 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4931 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u100 100),Z6108,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),(R Z6799 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7446,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7660,(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),Z5306,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,Z6347,Z2030,Z2030⟩,⟨(R Z2885 u52 52),Z6975,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u86 Z285 86),Z4470,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1302 26),(R Z5735 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2152 44),Z6535,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3200,Z7116,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z4781 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1501 26),Z5991,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2350,Z6723,Z2350,Z2350⟩,⟨Z3351,(R Z7237 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4988 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),Z6136,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2541,Z6821,Z2541,Z2541⟩,⟨Z3661,(R Z7522 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,Z7697,(R u65 Z116 65)⟩,⟨Z1129,(R Z5461 u120 120),Z1129,Z1129⟩,⟨Z2046,(R Z6387 u88 88),Z2046,Z2046⟩,⟨(R u26 Z2984 26),Z7015,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4552,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R Z5799 u102 102) u120 120),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6570,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z634 15),(R Z4846 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u78 Z2381 78),Z6746,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3467,(R Z7274 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R (R Z6178 u82 82) u88 88),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6846,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3706,(R Z7566 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z173,(R Z4100 u76 76),Z7753,Z173⟩,⟨Z1189,(R Z5507 u120 120),Z1189,Z1189⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z7051 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z392,Z4676,Z392,Z392⟩,⟨Z1400,(R Z5832 u120 120),Z1400,Z1400⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z7178 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4879,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1656 u88 88),Z6072,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,Z6766,Z2454,Z2454⟩,⟨Z3536,Z7331,Z3536,Z3536⟩⟩,⟨⟨Z948,Z5209,Z948,Z948⟩,⟨Z1933,(R Z6203 u82 82),Z1933,Z1933⟩,⟨(R u113 Z2731 113),Z6890,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3763,Z7590,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,Z7636,(R u65 Z29 65)⟩,⟨Z987,(R Z5280 u102 102),Z987,Z987⟩,⟨Z2007,(R Z6294 u88 88),Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R Z6949 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4354,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1290 26),(R Z5690 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2140 44),Z6499,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3162 127),Z7099,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R Z5962 u82 82),Z1480,Z1480⟩,⟨Z2327,Z6698,Z2327,Z2327⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7221 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4954 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1784,(R Z6115 u88 88),Z1784,Z1784⟩,⟨(R u113 Z2528 113),Z6806,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3632,(R Z7494 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,Z7669,(R u65 Z62 65)⟩,⟨(R u86 Z1059 86),Z5432,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2034,(R Z6359 u88 88),Z2034,Z2034⟩,⟨(R u49 Z2932 49),Z6983,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4498,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1306 26),Z5746,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2156,Z6542,Z2156,Z2156⟩,⟨Z3211,Z7120,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),Z4802,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1528 86),Z5999,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2356,Z6730,Z2356,Z2356⟩,⟨Z3375,(R Z7244 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z5001 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6146,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2549 49),Z6828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3670,(R Z7527 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,Z7729,(R u65 Z127 65)⟩,⟨Z1153,(R Z5477 u102 102),Z1153,Z1153⟩,⟨Z2050,(R Z6399 u88 88),Z2050,Z2050⟩,⟨Z2997,Z7026,Z2997,Z2997⟩⟩,⟨⟨Z366,(R Z4606 u102 102),Z366,Z366⟩,⟨Z1382,(R (R Z5804 u102 102) u120 120),Z1382,Z1382⟩,⟨(R Z2188 u108 108),Z6587,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3229,Z7148,Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4853,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6046 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u78 Z2390 78),(R (R Z6750 u82 82) u88 88),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3493,(R Z7292 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5035 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6186 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),Z6855,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3735,Z7570,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4120 u76 76),Z7764,(R Z190 u100 100)⟩,⟨Z1199,Z5604,Z1199,Z1199⟩,⟨Z2112,Z6454,Z2112,Z2112⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7067,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z401,(R Z4684 u120 120),Z401,Z401⟩,⟨(R u26 Z1408 26),Z5843,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6631,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3257 127),(R Z7190 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4886 u120 120),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2495,Z6772,Z2495,Z2495⟩,⟨Z3566,Z7355,Z3566,Z3566⟩⟩,⟨⟨Z960,Z5215,Z960,Z960⟩,⟨Z1937,(R Z6212 u82 82),Z1937,Z1937⟩,⟨(R u113 Z2739 113),Z6894,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3771,Z7596,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29063 ok29063)
