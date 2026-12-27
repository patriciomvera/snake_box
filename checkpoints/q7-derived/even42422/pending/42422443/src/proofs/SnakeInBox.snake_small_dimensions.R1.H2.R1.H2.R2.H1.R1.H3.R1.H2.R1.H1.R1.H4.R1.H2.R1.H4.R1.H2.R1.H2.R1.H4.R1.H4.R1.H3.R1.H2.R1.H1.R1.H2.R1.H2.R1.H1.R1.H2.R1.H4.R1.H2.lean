import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 990893079265738800) (lf 57349)) (node (lf 1315106069458231330) (lf 963865983540641816) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16040714383) (lf 1008926169741606984) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055))) (node (node (lf 22541666230281) (lf 3539321) (lf 129754720993336) (lf 22541666230281)) (node (lf 129204361715851) (lf 95662343831580) (lf 129204361715851) (lf 129204361715851)) (node (lf 12618104422856248672278) (lf 945830694914506760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 9002956938666584981512) (lf 16712130803) (lf 16712130803))) (node (node (lf 26940249612297) (lf 1080971124630487086) (lf 26940249612297) (lf 26940249612297)) (node (lf 101717107859607) (lf 954855485616898088) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 111057050353700) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 8560280119092047478796) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 9150368766067990708240) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 8265105211006091182126) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 1044942878508122180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408159) (lf 990893079265738788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597575) (lf 3342675) (lf 1098989367538040880) (lf 1597575)) (node (lf 100616656707719) (lf 123151745237016) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 1080977168588996686) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 1062924286098178056) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033271307) (lf 95668450910254) (lf 134153572876356) (lf 5033271307)) (node (lf 131403384971431) (lf 119852807815196) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 882810539720867852) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 81373255860236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 136352529055816) (lf 5570256915) (lf 5570256915)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 9932505108) (lf 1056889) (lf 1056889))) (node (node (lf 10478164980977407000588) (lf 1116971880478736400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 981884780365283382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 13557555274) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 15838576676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 101167015591986) (lf 4630683653)) (node (lf 57727649128487) (lf 113258019799064) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206032956583854226) (lf 9150666042126304673878) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 9127198728) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 100066497314840) (lf 9003002008747719229510) (lf 1140957195)) (node (lf 32439284424723) (lf 117656066375708) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057755) (lf 105013292859412) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 828739301008605196) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187346) (lf 1080943082922508304) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11585104749883086422042) (lf 9150593959243499175976) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047258149) (lf 115461539381296) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 127553281785876) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 9150593946049359642640) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 14765514844) (lf 16846266603) (lf 16846266603)) (node (lf 3277113) (lf 101166210285606) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 7305793459875714990136) (lf 79187223900077411688054791)) (node (lf 128105521160359) (lf 131949717749784) (lf 128105521160359) (lf 128105521160359)) (node (lf 134705007206611) (lf 127556167467103) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 7453367386077380771848) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301985295) (lf 92369915953192) (lf 134155183489116) (lf 5301985295)) (node (lf 1515669) (lf 8043564134837543878696) (lf 1515669) (lf 1515669)) (node (lf 8389369885) (lf 9932890132) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824900700) (lf 107761535320076) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642899) (lf 7822176171160722800656) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 1116988373153038382) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 882806688410271800) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 101158828245028) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 8321728536) (lf 270361) (lf 270361)) (node (lf 7315628101) (lf 1080987063388209210) (lf 7315628101) (lf 7315628101)) (node (lf 16175177957) (lf 5460866824533992112136) (lf 16175177957) (lf 16175177957)) (node (lf 3195205) (lf 111062083518506) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 90119) (lf 3490125) (lf 13153894448) (lf 90119)) (node (lf 1368103) (lf 95665833492504) (lf 1368103) (lf 1368103)) (node (lf 16174932113) (lf 1117015860944044104) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385))) (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 9003002001051137835064) (lf 79790579942186610048679940)) (node (lf 15906201741) (lf 1116988373152940060) (lf 15906201741) (lf 15906201741)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 134149546344456) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872712) (lf 954870335600754742) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 135801968418983) (lf 1080956277062320168) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821409) (lf 778276) (lf 17248821409) (lf 17248821409)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 7822239221555506102288) (lf 6107144219) (lf 6107144219)) (node (lf 56630687883271) (lf 8855446057362144362542) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 1098986074036666436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 990899676335603748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1098993765584617520) (lf 1335443)) (node (lf 6715398561535624495238) (lf 113254932742168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 8855446078252865290324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 91268592222216) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033517067) (lf 756694357259911184) (lf 8707908145663846449220) (lf 5033517067)) (node (lf 1071961176664260750) (lf 8322088988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 909832137485139980) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 9002677717688710758412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 1080980469741125716) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 8043735271623384268840) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892547) (lf 12819185706) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 1098959680723877908) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 100063880216630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 990902975072010314) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 1062977062656868388) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 9002902918560800620594) (lf 13221568645)) (node (lf 31339370061861) (lf 116556554731544) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045651) (lf 1008926171620704346) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 1098953083654111240) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 131948912074776) (lf 129755928952906) (lf 9731940491)) (node (lf 11289920815357025861650) (lf 1080987063388209180) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369947) (lf 105013292957716) (lf 8389369947) (lf 8389369947)) (node (lf 8255135803) (lf 990868890009862156) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408787) (lf 783705503086903312) (lf 14295408787) (lf 14295408787)) (node (lf 8657510449) (lf 1116985074887098408) (lf 8657510449) (lf 8657510449)) (node (lf 7852564549) (lf 127556167467056) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 8707908119275567382548) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 1116971880747565072) (lf 1826971) (lf 1826971)) (node (lf 129207314768011) (lf 1116992771468492854) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 15570108511) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 108862791794726) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 127555698237606) (lf 92362869375004) (lf 127555698237606) (lf 127555698237606)) (node (lf 134704470319253) (lf 860268901815189512) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114405) (lf 8707745983091911983112) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892722831) (lf 927848736896958504) (lf 8707908158857985982556) (lf 13892722831)) (node (lf 134152768077972) (lf 783718702461075496) (lf 134152768077972) (lf 134152768077972)) (node (lf 14832845012) (lf 1062954525352886292) (lf 14832845012) (lf 14832845012)) (node (lf 1056863) (lf 108861046964236) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 8855193839290336739344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5704851525) (lf 963865983540854830) (lf 5704851525) (lf 5704851525)) (node (lf 6912794663) (lf 12348809272) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 393252) (lf 3375385) (lf 3375385))) (node (node (lf 794657) (lf 92363808899096) (lf 794657) (lf 794657)) (node (lf 1495254456089526340) (lf 136347764326458) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584211047) (lf 7453115184498247565320) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 9003074050948594499626) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1098986069003108400) (lf 1106053)) (node (lf 56628540137479) (lf 954863182198259736) (lf 56628540137479) (lf 56628540137479)) (node (lf 16107815056) (lf 136347764326472) (lf 16107815056) (lf 16107815056)) (node (lf 62129722695729) (lf 765686706262540296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 92918464454789) (lf 3506557) (lf 8117459212916736180292) (lf 92918464454789)) (node (lf 26941189349415) (lf 1008906378532012060) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553853078) (lf 860268902083624972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 8707908112678497615880) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 113262784528456) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 954855485617012776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 129755190755364) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 9932406804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119857170497674) (lf 79169669513232) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821732469624815622) (lf 1080959576402952238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 13289119814) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 13288128548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3359067) (lf 16375513136) (lf 872488965)) (node (lf 8486322024707295297670) (lf 123151745351704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 1080980467123880020) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 93467615510536) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 79169669586960) (lf 115462009143366) (lf 13624254603)) (node (lf 3288719377) (lf 981901273039798300) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956933029675210) (lf 9396019212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 909804095509135372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 756683904919994384) (lf 12013756563) (lf 12013756563)) (node (lf 16711622825) (lf 954855488301465640) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 1062954526829281322) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 8855391997673941401616) (lf 778267) (lf 778267)) (node (lf 1477237857281671176) (lf 8265096208204882935862) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 828753594659766310) (lf 3195187) (lf 3195187)))) (node (node (node (lf 882786900221427845) (lf 3342691) (lf 115460666966066) (lf 882786900221427845)) (node (lf 57728185999397) (lf 117656066375704) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158293) (lf 9150666047623862812768) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 8560090965708674318344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 100066497314844) (lf 8707908148962381332554) (lf 1140973579)) (node (lf 133602945163411) (lf 131949717749788) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 882810540257738772) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 97865930522636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 1008885487810871312) (lf 1677910035) (lf 1677910035)) (node (lf 175930450772000) (lf 8264961095818015064110) (lf 175930450772000) (lf 175930450772000)) (node (lf 16443580645) (lf 891817741525762098) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 909818389160312868) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 3892543512) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 131948912115770) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 15839518828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 127554489745446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 127555698237576) (lf 963862685005709340) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470204565) (lf 105012487651336) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8117459179931387346952) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 1080956280485314600) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508531) (lf 7822239234749645635624) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 12818186276) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8707773006888699510796) (lf 974959) (lf 974959))) (node (node (lf 18143619751945) (lf 783705503892357136) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 95665833705518) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 1062954527768805432) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 134148203610148) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 1008898681950502936) (lf 303139) (lf 303139)) (node (lf 12322920488879339946054) (lf 113258019799112) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 8707493781512778776584) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 990889780730806320) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 1062958370958917680) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 100063880069144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242032) (lf 909801896485879816) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 92368641532038) (lf 3408255) (lf 115461874925636) (lf 92368641532038)) (node (lf 11142328842871013457934) (lf 136347495383068) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825608357357961242) (lf 860280996711710732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 6567707499954620760076) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 131948912115747) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 1116985074618269736) (lf 3825655849) (lf 3825655849)) (node (lf 106994141370981130044981282) (lf 14966636582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 93468420816916) (lf 8658067553) (lf 8658067553))) (node (node (lf 10477894764999764770828) (lf 963849490866438160) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575865442498) (lf 1080963973643714614) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 1062958376529264710) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 1062960569982205988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1062977062656868400) (lf 1409392645)) (node (lf 22542605918217) (lf 981897974504865816) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 981902374833176662) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 828737101985349640) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 79173159247888) (lf 129755660517446) (lf 13624369291)) (node (lf 7583703081) (lf 116556554731548) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 1044912086343999500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 1062926485121433612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 79169669234704) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 8855419032465845207080) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 107764957872176) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8707773011286746021908) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 8855401004873196158992) (lf 1319067) (lf 1319067)) (node (lf 5302214667) (lf 8265105215404137693238) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 990907373118521426) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 1044926379994775590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 129754318340146) (lf 2617319431)) (node (lf 57727649128457) (lf 1080987063388209176) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 105012756471820) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 7453313342881852227592) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154239499) (lf 131954482479132) (lf 129756465823826) (lf 3154239499)) (node (lf 16443187379) (lf 783718698971414568) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057693) (lf 909808494965243924) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 101164465455116) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838659603) (lf 6715371526736136437776) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 95662343929902) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 990896933328093234) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 1062940778772611108) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 119852807454744) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 1080980466318344250) (lf 5033730061) (lf 5033730061)) (node (lf 7584194661) (lf 1062970465587028060) (lf 7584194661) (lf 7584194661)) (node (lf 3506497) (lf 11408900138) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 115461069619256) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 1116985074618007580) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098995421161226388) (lf 1004410478170505224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896951) (lf 8560199052099731406856) (lf 7986896951) (lf 7986896951))) (node (node (lf 9346855575561) (lf 107214061240366) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512781245968597014) (lf 9150404808059149271080) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827031) (lf 122608700391460) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 120955675049996) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598996) (lf 7895990169053459496976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1026937276495052932) (lf 8265096203806836424750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1004413780731969604) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 882806686598234148) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 819750793317302296) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 116556554731592) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 666607514862911496) (lf 16175194319) (lf 16175194319)) (node (lf 3457353) (lf 891813885987192880) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 1044936275599491120) (lf 90117)) (node (lf 10773348921001831055364) (lf 1008901980485435416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 1117012562409111624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023))) (node (node (lf 40133852274697) (lf 3187075) (lf 134152767569976) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 954858784151683100) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248573974) (lf 12818907144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 120955406614536) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 1116988376039227438) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 963862685005856808) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 115461539381284) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 783705508321542160) (lf 1946378259) (lf 1946378259)) (node (lf 43435608825863) (lf 8855401021365870575662) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500754985) (lf 1044942872669577284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 1044936275599491108) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3424597) (lf 14093533232) (lf 1204363)) (node (lf 127005875314855) (lf 131948912001048) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 8855401042256591503444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 1098953083654012936) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885804043) (lf 13086818339) (lf 8560280149878373056580) (lf 2885804043)) (node (lf 131403384938639) (lf 123151745351708) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 8117234002149041668108) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 8322089027) (lf 5570453523) (lf 5570453523)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 891817740988891178) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 990873288056373268) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875768844) (lf 79173159288848) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729259987013) (lf 1008906378532159542) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 13556768842) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 16375513124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 107764085456946) (lf 4630814725)) (node (lf 31338833174537) (lf 1008922871206674456) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 1080981566635507798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946263563) (lf 13086818328) (lf 115462277578826) (lf 1946263563)) (node (lf 63225878470707) (lf 1008926169741606940) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 81370236092436) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 882782497342357516) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981044251920580612) (lf 1116971880478343184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 1008898683830009896) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1564720) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 129752305074196) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1008885489690476560) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 1008906380411404342) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 14764728412) (lf 15906726091) (lf 15906726091)) (node (lf 3309881) (lf 8560118003799113007142) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 7453367412465659838520) (lf 9597689991)) (node (lf 128104447402121) (lf 136347764326424) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785941) (lf 134153237332063) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114419) (lf 107761266884616) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 92369916067880) (lf 129757942218856) (lf 9731956875)) (node (lf 2007225) (lf 8264925063722461151272) (lf 2007225) (lf 2007225)) (node (lf 123709890978005) (lf 990896931314827284) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 8117450174931155845132) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 7895963147455695224848) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 95665833590830) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 891817741928415288) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 107756703318052) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 783718697226534936) (lf 6509830169) (lf 6509830169)) (node (lf 6241689613) (lf 1117015860944044090) (lf 6241689613) (lf 6241689613)) (node (lf 131957302051044) (lf 630578717038575624) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260741) (lf 120957688315946) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 990899676335603760) (lf 155655)) (node (lf 30239724216359) (lf 100059450884120) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079569) (lf 123153624596552) (lf 16175079569) (lf 16175079569)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 8707908139066776682552) (lf 79791760605864921497911300)) (node (lf 1941645) (lf 95665833492508) (lf 1941645) (lf 1941645)) (node (lf 1108007568553951430) (lf 1044940126038065160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 8560280116893024223240) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436856328) (lf 1008906383028650038) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 135801968320663) (lf 1116985074618155048) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564941984) (lf 120959097602084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 747678904554389524) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 8855256889685120040976) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9150593962542034059310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 909835989198389318) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 1044942872669356068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3473751) (lf 14764703792) (lf 1597587)) (node (lf 8486322024707362447522) (lf 116553870278680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222074355730) (lf 9150593983432754987092) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248952553) (lf 8117315064743311228936) (lf 17248952553) (lf 17248952553))) (node (node (lf 9597722763) (lf 756683906732064784) (lf 9003056050843736145988) (lf 9597722763)) (node (lf 1071961176664227982) (lf 1008919572671741980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 1004413776973873164) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 747674506507878412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 1080987066810892384) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 8265096200508301541416) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 11409285162) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 97866467393556) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 927820696397660176) (lf 778273) (lf 778273)) (node (lf 1477237857281687620) (lf 8265069186607118663734) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117020816129425576) (lf 1044946177043005514) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211569) (lf 1099005860212703268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 111062620389426) (lf 10000375941)) (node (lf 26940786647049) (lf 1008923970718318616) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995624981) (lf 9150666044325327929434) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940485) (lf 136350381572120) (lf 134153975529546) (lf 9731940485)) (node (lf 12282388627) (lf 1117015860944044060) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 860285395295158292) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 1062926485121531916) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408773) (lf 819734300642738192) (lf 14295408773) (lf 14295408773)) (node (lf 175925618933792) (lf 819750793585803310) (lf 175925618933792) (lf 175925618933792)) (node (lf 7852564517) (lf 129755190755376) (lf 7852564517) (lf 7852564517)) (node (lf 3457287) (lf 91262686642212) (lf 3457287) (lf 3457287))) (node (node (lf 1237135) (lf 92361661317144) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 116553870278714) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 15571083368) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 111061815083046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 127554691580040) (lf 92363808899100) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206597) (lf 666607518017028104) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 9002893888271801679880) (lf 16712114389) (lf 16712114389))) (node (node (lf 11745222795) (lf 963862690173468712) (lf 9003056064037875679324) (lf 11745222795)) (node (lf 1499191) (lf 819747495050919976) (lf 1499191) (lf 1499191)) (node (lf 15034196180) (lf 1098983322371915796) (lf 15034196180) (lf 15034196180)) (node (lf 1007735) (lf 9002902897670079692812) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 9150341744470226436112) (lf 13745439023113) (lf 13745439023113)) (node (lf 6778593349) (lf 1008901980485648430) (lf 6778593349) (lf 6778593349)) (node (lf 16040927463) (lf 14966784056) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 120952453464100) (lf 3408153) (lf 3408153))) (node (node (lf 15100813457) (lf 927833887449874456) (lf 15100813457) (lf 15100813457)) (node (lf 1495245658788495372) (lf 954876376337989704) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584211023) (lf 76974940848136) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 828760191729549360) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 945864778902454320) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1008906378532012056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429406352) (lf 8855392031758801862734) (lf 131956429406352) (lf 131956429406352)) (node (lf 70926084153393) (lf 74770012209160) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 79174032212100) (lf 3539325) (lf 111063828348996) (lf 79174032212100)) (node (lf 26941189349391) (lf 1080963973643681820) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 666609717040283660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 9003056017858387312648) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 117660831105096) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 981877083783888936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 134153237332004) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1062930883167944724) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 1080943082922786832) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1116988373421981742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 13288333382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 13556596772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1044956066809086000) (lf 1409359877)) (node (lf 1384489) (lf 131948912115736) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 1117009264142909524) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 8560054936911655288840) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 107212047974416) (lf 8117513257211776352326) (lf 11476787339)) (node (lf 7583703087) (lf 1008922871206674460) (lf 7583703087) (lf 7583703087)) (node (lf 8191345281055680184474) (lf 14966423564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 9395535884) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 783705503086870544) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475176) (lf 8265105207707556298792) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 9150539902853831098384) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1098989372571549770) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 882796790993518630) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3178857) (lf 8560235103986494619698) (lf 1105927)) (node (lf 57727112224777) (lf 1008926169741606936) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045637) (lf 1080987064193646688) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159701) (lf 9002812823478508863496) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973575) (lf 10939334684) (lf 9003074068540780544074) (lf 1140973575)) (node (lf 1089971177395601554) (lf 136347764326428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 891817739512496148) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 8117369110137863028748) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 1080943082922541072) (lf 1677910023) (lf 1677910023)) (node (lf 1441222253261226016) (lf 8855256906177794457646) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 15638241477) (lf 909832140035276850) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 11140382756) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 4832067608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 136347495497786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 16376127604) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 129753513033766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 111063023042616) (lf 13356032135)) (node (lf 1400875) (lf 981877083783626780) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 860285394489851912) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147495) (lf 8707754990291166740488) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 92369916493864) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 7896026211044618059816) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 105015306240036) (lf 778319) (lf 778319)) (node (lf 974943) (lf 9002920912068589207564) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 783705504831881232) (lf 31337759285257) (lf 31337759285257)) (node (lf 125358554259650) (lf 7822347324439237607470) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 891820491177246788) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 891810587452260388) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1080956277062172696) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1008922871206674504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110620845065368920025317422) (lf 9002641686692668473352) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342663) (lf 1044932977064558640) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 13556596784) (lf 1138823)) (node (lf 100617059377319) (lf 4832313368) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209264) (lf 9127100424) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 92368641532036) (lf 3473791) (lf 120959433146436) (lf 92368641532036)) (node (lf 11142328842871013425166) (lf 113254932742172) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 104576584825608357357895706) (lf 105012756086796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 7231790286609372577804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 131952334995528) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 92367298822184) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 105014769352746) (lf 1892581) (lf 1892581)) (node (lf 1056893) (lf 8707628896098669903892) (lf 1056893) (lf 1056893))) (node (node (lf 85837127537679366701088780) (lf 981863889644355600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 963883583311200390) (lf 1116992771199549494) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 1098987173548294214) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 14093533220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1099005860212703280) (lf 2483134469)) (node (lf 57727112241189) (lf 1008919572671741976) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056162730178) (lf 8855446079352376918102) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 882780298319101960) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 10938974232) (lf 134153707094086) (lf 13624500363)) (node (lf 7583703057) (lf 1008923970718318620) (lf 7583703057) (lf 7583703057)) (node (lf 1810525) (lf 1062954524816015372) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 91268860657676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944596496403) (lf 954842291477086224) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197357163462698) (lf 9150566937645734903848) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 7315726437) (lf 122608700391472) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 9002920916466635718676) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 963849493416689680) (lf 1319063) (lf 1319063)) (node (lf 7181393995) (lf 8855401025763917086774) (lf 7181393995) (lf 7181393995)) (node (lf 8255266859) (lf 1044950575089516626) (lf 8255266859) (lf 8255266859)) (node (lf 3424567) (lf 1062940778772693030) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 134152364916786) (lf 4764803079)) (node (lf 57728185999369) (lf 1117015860944044056) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544308438262509879364) (lf 105013293342740) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724918087124272316500) (lf 101164197019656) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301723147) (lf 136350381572124) (lf 134154512400466) (lf 5301723147)) (node (lf 1466517) (lf 7600842277067709333544) (lf 1466517) (lf 1466517)) (node (lf 8389369941) (lf 945860935041040404) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 8560117989505461846028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659591) (lf 756683906128085008) (lf 5838659591) (lf 5838659591)) (node (lf 614467) (lf 954858784151781422) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1044940128856637490) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 909820588183601188) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 123151744991256) (lf 270365) (lf 270365)) (node (lf 7315628107) (lf 1117009263874179130) (lf 7315628107) (lf 7315628107)) (node (lf 8389533805) (lf 1062977068226936936) (lf 8389533805) (lf 8389533805)) (node (lf 3522881) (lf 1062942977795948586) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 8117513249515194957880) (lf 40133852209159)) (node (lf 11745452171) (lf 92367298560028) (lf 11745452171) (lf 11745452171)) (node (lf 9003002017000365523092) (lf 891817738707189768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 8707773004689676255240) (lf 7986798679) (lf 7986798679))) (node (node (lf 26939175854093) (lf 963865988708352046) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 819747499480105000) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 108864469516324) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 127552744914956) (lf 2105591) (lf 2105591))) (node (node (lf 10330428896601853558792) (lf 8043564121643404345360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026937276495052932) (lf 8855392014166615818286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 13154902084) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 891813885987192868) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 95661404307480) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 1080981565829988424) (lf 13893197967) (lf 13893197967)) (node (lf 16175194287) (lf 6567707497755597504520) (lf 16175194287) (lf 16175194287)) (node (lf 3539273) (lf 909828284765110320) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 1062950674377408560) (lf 155653)) (node (lf 10773348921001831055364) (lf 1080959575597105176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079631) (lf 119855089664072) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 81372987424776) (lf 16040714415) (lf 16040714415))) (node (node (lf 40134926016521) (lf 3219847) (lf 8560280143281303289912) (lf 40134926016521)) (node (lf 1400973) (lf 1008901980485435420) (lf 1400973) (lf 1400973)) (node (lf 135804116164807) (lf 9127583752) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 127552476479496) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035244958226898321416) (lf 95668451377198) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669463) (lf 981877083783774248) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248821469) (lf 115455096930340) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 9003001976861882023948) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 819734300911386640) (lf 1946378251) (lf 1946378251)) (node (lf 56630687899719) (lf 9150566940944269787182) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 1062957277017636932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 909834881834975268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3539285) (lf 990907372917112880) (lf 1335435)) (node (lf 100617059360903) (lf 136347495383064) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 8265123246295321624660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5033287691) (lf 131954482479139) (lf 8707854102468317904964) (lf 5033287691)) (node (lf 855780147877691534) (lf 131948912115740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 891817738975625228) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 8559955859918876213260) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 13087244360) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 927833890537193512) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 1044916484390125588) (lf 1056881) (lf 1056881))) (node (node (lf 270363) (lf 7822347307946563190800) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 1080963973643829302) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 14966931530) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 1044956066809085988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 108863597101106) (lf 9463472261)) (node (lf 57728185999399) (lf 1080980466318344216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1044909887320358920) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946296333) (lf 116553870237720) (lf 120959835799626) (lf 1946296333)) (node (lf 11289920815357227327522) (lf 1117012562409111580) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605909) (lf 747678908379611156) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 909804095509233676) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 79173158895632) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 9150666016837537234984) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 778288) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 134150351650836) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 9150666003643397701648) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 9150666024534118629430) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 14967079004) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 107763280150566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 107764488110136) (lf 10134560903)) (node (lf 128105521160329) (lf 783718697226534940) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470319301) (lf 860264503768612872) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 8117450172732132589576) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956871) (lf 107213658587176) (lf 134155988795496) (lf 9731956871)) (node (lf 16443187349) (lf 8855220874082240544808) (lf 16443187349) (lf 16443187349)) (node (lf 123160135155924) (lf 990873288258060308) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056887) (lf 8707745985290935238668) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 8043537100045640073232) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 927837185985019950) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 909832140437930040) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 108856349163556) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 819747494782369816) (lf 270353) (lf 270353)) (node (lf 7315431437) (lf 1117024657037197370) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 630578717843881992) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 127554758180906) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 1044942872669356080) (lf 155659)) (node (lf 56628540203047) (lf 100060390408216) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107962574) (lf 1117024657037197384) (lf 16107962574) (lf 16107962574)) (node (lf 62129856946225) (lf 9002677715489687502856) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 7453376426261984362564) (lf 79791760605869319544422404)) (node (lf 15839084684) (lf 100060390408220) (lf 15839084684) (lf 15839084684)) (node (lf 999917328870719638) (lf 1062954524547579912) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 8707854069482969071624) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 1116992774085738550) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 92367298707496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 120952655151140) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 81367081975828) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 9150404794865009737744) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 1008901982364893230) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 945864786217418822) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 1062957271447273508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 15570108464) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 117653516124184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 1008922873085821012) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403029131) (lf 783715955024183312) (lf 9003074065242245660740) (lf 10403029131)) (node (lf 3288719401) (lf 1080977167783411740) (lf 3288719401) (lf 3288719401)) (node (lf 138003407855771) (lf 945860934504169484) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 828739301008506892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 1117015863829921888) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 8855392010868080934952) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 990896932791222314) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 101165002326036) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 7896161305839299887120) (lf 221207) (lf 221207)) (node (lf 1477220814650114056) (lf 8855364996966898057270) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1117024664621465768) (lf 1062960575552520266) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244337) (lf 1099008059235991588) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 8117477217419641045042) (lf 13221601413)) (node (lf 57727649128485) (lf 1080981565829988376) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135158341) (lf 1080983765658763354) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 7748434226463977652232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174300680324) (lf 92369915805724) (lf 8560280153176907939914) (lf 79174300680324)) (node (lf 16308953267) (lf 123153624596508) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 860288693830090772) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 6789203536828359393292) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558232961156) (lf 79169669267472) (lf 116558232961156) (lf 116558232961156)) (node (lf 175930450837552) (lf 819750794525327406) (lf 175930450837552) (lf 175930450837552)) (node (lf 6778560549) (lf 134153237332016) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 828753594659684388) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 95660598853656) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 119852807815226) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 15839256684) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 8560199068592405823526) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 108863999754296) (lf 13355835527)) (node (lf 1044936279962468488) (lf 927833887449874460) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330671253) (lf 105012487553032) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 7453376393276635529224) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892706443) (lf 963877533915988008) (lf 9003074085033454960744) (lf 13892706443)) (node (lf 31339772796967) (lf 819747495990444072) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 105014769303588) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 111060070252556) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301653) (lf 756683910557270032) (lf 31337759301653) (lf 31337759301653)) (node (lf 4899512325) (lf 1080959575597318190) (lf 4899512325) (lf 4899512325)) (node (lf 16577798375) (lf 990896933730746424) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 127550328537124) (lf 3424537) (lf 3424537))) (node (node (lf 15033704592) (lf 954855485616750616) (lf 15033704592) (lf 15033704592)) (node (lf 1495254456089477132) (lf 1080977167783411784) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7584210991) (lf 8117197971152999383048) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 882803388063301680) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 13288128560) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 1080963973643681816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131956429406352) (lf 9150539936938691559502) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 828737101985251336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 756683911430455428) (lf 3359103) (lf 8117477227315245695044) (lf 756683911430455428)) (node (lf 61026184060971) (lf 1116992771199516700) (lf 61026184060971) (lf 61026184060971)) (node (lf 1794139) (lf 105012755988492) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 9003074032256896827400) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 119859854393416) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1008898681950765096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 12819152934) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 747678905225494548) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143888187405) (lf 927820693310603280) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 100060390441014) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 14966898758) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 990902974870536228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 1062970465587003440) (lf 2483101701)) (node (lf 26940786663461) (lf 136347495497752) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410819158163) (lf 8265123247394833252438) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896947) (lf 8707628889501600137224) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 1080971122617221136) (lf 120959567364166) (lf 13624270987)) (node (lf 62125695688721) (lf 1080980466318344220) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 990868890009763852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 8855401018067335692328) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 105015306240048) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 954842294161932304) (lf 778263) (lf 778263)) (node (lf 6107553867) (lf 9150539923744552026166) (lf 6107553867) (lf 6107553867)) (node (lf 7315742795) (lf 14094426194) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 11140464678) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 120958225186866) (lf 1006706695)) (node (lf 31339370061833) (lf 1080983764853276696) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 1117015861212676192) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 7231952413996934955016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 13086818332) (lf 120960372670546) (lf 3154255887)) (node (lf 1515699) (lf 6715398561528040243240) (lf 1515699) (lf 1515699)) (node (lf 8389402717) (lf 891794096455729172) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 7231952416195958210572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1116971880478375952) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 9150404811357684154414) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 12819251250) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 990883183660941348) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 113254932381720) (lf 1318945) (lf 1318945)) (node (lf 6241738821) (lf 8322089018) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 16375513183) (lf 7584194667) (lf 7584194667)) (node (lf 3440961) (lf 8707908129171172032550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 8117477220718175928376) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1008898681950502940) (lf 32438747488267) (lf 32438747488267)) (node (lf 990909030104334484) (lf 860288693024784392) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 111059801817096) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 819750800632234030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 8264961092519480180776) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 107764957872164) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 115458116829196) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 7600842263873569800208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 116561454579844) (lf 9150512897748741242926) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 909834889686761540) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 909824986230177828) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1116985074618007576) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 1080980466318344264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 666607514057605128) (lf 16175194347) (lf 16175194347)) (node (lf 3375433) (lf 1098976173398310960) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 990902974870536240) (lf 1204359)) (node (lf 96218610196615) (lf 113254932627480) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 1008919574550937678) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132188991536) (lf 990866690986508296) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1138699) (lf 3506559) (lf 127556503011396) (lf 1138699)) (node (lf 11142328842320922066958) (lf 116553870278684) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 7305577262904345001996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 131948912115779) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 7822347321140702724136) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 882786895388868628) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875818004) (lf 1008885487811231760) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 954863182198407222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 945866985240674378) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 14764703780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 1099008059235991600) (lf 4630618117)) (node (lf 31339370061863) (lf 1080977167783411736) (lf 31339370061863) (lf 31339370061863)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 909801896485978120) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 92369915805720) (lf 8560280150977884684358) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1080981565829988380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555817045) (lf 1062972117002059788) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 8560036924712169029644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944596496389) (lf 981863889643962384) (lf 15944596496389) (lf 15944596496389)) (node (lf 1414197357163462682) (lf 981877086065737768) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7852597349) (lf 108864469516336) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 115458653700116) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 6107521035) (lf 8265123229802647207990) (lf 6107521035) (lf 6107521035)) (node (lf 7181262891) (lf 1044950569250971730) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 1098969576328527910) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 8560280139982768406578) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 123153624596504) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12544200348022960848916) (lf 12818571312) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101522781798484) (lf 8560117987306438590472) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239495) (lf 783718705078321192) (lf 127558113624156) (lf 3154239495)) (node (lf 2007219) (lf 7822203205952626606120) (lf 2007219) (lf 2007219)) (node (lf 6241820701) (lf 945837291984273428) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 8707691942095406694412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 756683907067609104) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 1008901980485533742) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1062954527366152242) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 11408850980) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 131948911755288) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 1080983764853276730) (lf 6241738765) (lf 6241738765)) (node (lf 13429788193594314408036) (lf 1099005865245966440) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 101166478721066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 120958627840056) (lf 13745036271621)) (node (lf 15772016811) (lf 819750793317302300) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653250196) (lf 909832137216704520) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 115457848393736) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854089) (lf 1008901984982138926) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957911) (lf 92363809046568) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 108858027065380) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 129751768203276) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598984) (lf 8264925050528321617936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630279) (lf 9150539919346505515054) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 909828284765110308) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 95662343831576) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1117010363385823304) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 6789068426640514777096) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 945857082320945200) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 909834881834975280) (lf 286725)) (node (lf 1315106069256880132) (lf 1116988373152940056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101190289) (lf 1080987063388209224) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 40134926082057) (lf 3375485) (lf 8707854095871248138296) (lf 40134926082057)) (node (lf 1941675) (lf 1080959575597105180) (lf 1941675) (lf 1941675)) (node (lf 118211661586583) (lf 990896930509520904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 129751499767816) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244966473436872716) (lf 107214598111286) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 100617327796375) (lf 1008898681950650408) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304993) (lf 1564708) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 8707908114877520871436) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 819734301850910736) (lf 3959660571) (lf 3959660571)) (node (lf 47833655336967) (lf 981880384600621102) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642313) (lf 1062972120760156228) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 13153894436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1044950569250865200) (lf 1597579)) (node (lf 127005875364007) (lf 8321974296) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 981901275321548884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 7231871349203642138632) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885902347) (lf 89619861569552) (lf 9003002007648207601732) (lf 2885902347)) (node (lf 1071961176664260774) (lf 136347495497756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 891789698409218060) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 8707529812508821061644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 7896161319033439420456) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 945860936517435434) (lf 1990887) (lf 1990887)) (node (lf 1056865) (lf 1062930883168043028) (lf 1056865) (lf 1056865))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1116992771199664182) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 990902981514461258) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 1062970465587003428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 8117459203021131530290) (lf 10000343173)) (node (lf 57727112241161) (lf 1117009263874179096) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9150593986731289870426) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 1062924286098276360) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 123156241842200) (lf 127556905664586) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 119855089664028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 860280997248581652) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255266875) (lf 9395634188) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981046451145187332) (lf 756683904920027152) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825606689) (lf 1080956277868068904) (lf 3825606689) (lf 3825606689)) (node (lf 7315693605) (lf 120959097602096) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 8560280123490093989908) (lf 3416479) (lf 3416479))) (node (node (lf 1564827) (lf 1080943083728535568) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 1080963974449463350) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 15570821224) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 8560172046994641551398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 8117450199120411656248) (lf 11208302727)) (node (lf 101166412513416) (lf 819747494782369820) (lf 101166412513416) (lf 101166412513416)) (node (lf 117112149942421) (lf 630578720997998600) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 8560172030501967134728) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745239183) (lf 927833893154439208) (lf 134156257230956) (lf 11745239183)) (node (lf 2007189) (lf 9150368779262130241576) (lf 2007189) (lf 2007189)) (node (lf 15034196186) (lf 1044940126843371540) (lf 15034196186) (lf 15034196186)) (node (lf 1056879) (lf 9002893890470824935436) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 8264898028930557345808) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 954858784151896110) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 12819300408) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 111055640854564) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 92362869375000) (lf 6509830161) (lf 6509830161)) (node (lf 7315628045) (lf 131949717749818) (lf 7315628045) (lf 7315628045)) (node (lf 7584211051) (lf 7231754255613330292744) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 129753781469226) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 927841584031383576) (lf 56628003266567) (lf 56628003266567)) (node (lf 15034073232) (lf 131949717749832) (lf 15034073232) (lf 15034073232)) (node (lf 62129856913457) (lf 747672307484622856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92918464454791) (lf 3473789) (lf 108864805060676) (lf 92918464454791)) (node (lf 1433647) (lf 954863182198259740) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 1098983321566609416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 9003001974662858768392) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 13086818362) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 927833887450136616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 127556167467044) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 882786895388770324) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 819734305340571664) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 9150666020136072118318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 945864779774967878) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 1098986069003108388) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3539287) (lf 15838576688) (lf 1089541)) (node (lf 8486322021408760414342) (lf 119852807815192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 9150666041026793046100) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 878297594512916496) (lf 111063962566726) (lf 11476770955)) (node (lf 62125695688745) (lf 1117005965339246620) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407790235) (lf 12818939916) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 882782497342259212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 79166716444688) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 9150539916047970631720) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925315) (lf 990885382885965866) (lf 1925315) (lf 1925315)) (node (lf 141303889133792) (lf 8117396136133673811988) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 221199) (lf 8265096187314162008080) (lf 221199) (lf 221199)) (node (lf 1477237857281687560) (lf 9150512902146787754038) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117024664621449384) (lf 1062960569982378058) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162419) (lf 93469628776486) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 9002920932959310135346) (lf 13221666949)) (node (lf 31338833158153) (lf 1117010363385823256) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 1117012562677792858) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 97865662087176) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 95668450738204) (lf 8707854105766852788298) (lf 1171471)) (node (lf 16308920467) (lf 1117024657037197340) (lf 16308920467) (lf 16308920467)) (node (lf 6510321749) (lf 828743701672427540) (lf 6510321749) (lf 6510321749)) (node (lf 138004951548122) (lf 7748434228663000907788) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 1237015) (lf 954842291477118992) (lf 1237015) (lf 1237015)) (node (lf 175930450837536) (lf 7822239238048180518958) (lf 175930450837536) (lf 175930450837536)) (node (lf 15906709733) (lf 882810542271004722) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 882796790993436708) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 100059182235672) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 123151745351738) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 15838576735) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 120957419880486) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 8117459206319666413624) (lf 11208417415)) (node (lf 1044936279962468488) (lf 954855485616750620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206549) (lf 860280996443275272) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 108860778528776) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222791) (lf 1008898686447255592) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796951) (lf 7600878305864728363048) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 93464864047140) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 8117477196528920117260) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301641) (lf 6715398548333900709904) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 1116988373153153070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1044940129259290680) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 129749620228132) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 963862685005709336) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1117005965339246664) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8559919828922833928200) (lf 7449927727) (lf 7449927727)) (node (lf 3260743) (lf 11945787440) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 990900775847247920) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1116992771199516696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107962512) (lf 8043744299713359953998) (lf 16107962512) (lf 16107962512)) (node (lf 13577312605488510992432) (lf 882780298319003656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 92368171745412) (lf 3383707) (lf 9002920942854914785348) (lf 92368171745412)) (node (lf 61026049777679) (lf 131948912001052) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 76972189581324) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 666609713080860684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 720655664502898824) (lf 123158389325896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1080956277062434856) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 11140849702) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 91269397528596) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 954842291477479440) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 954863182198292534) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 1044943978019749958) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 1044946171204288548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1098999263142838320) (lf 4630585349)) (node (lf 31338833174565) (lf 8322088984) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 8855419057754612645974) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 801715503818473480) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 79173158985744) (lf 127556637229126) (lf 11476885643)) (node (lf 3288670225) (lf 1117009263874179100) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029609626) (lf 1044940126306500620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1044912086343516172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 79168729710608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 963862687556223016) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 105015708942384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 111060607123476) (lf 3219847) (lf 3219847))) (node (node (lf 10551960966120767406094) (lf 8265105194513416765456) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7181295691) (lf 954863184882860086) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 14093639762) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 990883183661023270) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 127555295051826) (lf 1543577607)) (node (lf 57728186064937) (lf 119855089664024) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045589) (lf 1117024657305698416) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 7305739390291907379208) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 123156241842204) (lf 127557442535506) (lf 5301739535)) (node (lf 12416606357) (lf 783718698031890472) (lf 12416606357) (lf 12416606357)) (node (lf 6510321693) (lf 909832138022010900) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 7453313345080875483148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 6420223621556246741008) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 819750798014988334) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 11946156082) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1044926379994693668) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 116553869918232) (lf 2214830105) (lf 2214830105)) (node (lf 7315480645) (lf 1008922871206674490) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 1062970471157170268) (lf 8389501035) (lf 8389501035)) (node (lf 3473729) (lf 9003074048749571244070) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3375481) (lf 8707773031077955321912) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1080956277062172700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098999269653364884) (lf 882810539452432392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 8117477194329896861704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 95668450836526) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 8855256902879259574312) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827035) (lf 107758515421220) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899614) (lf 8117513225325939146764) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10330320810210796666888) (lf 7822203192758487072784) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 125357547602052) (lf 7896161322331974303790) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 909834883244310596) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 11945787428) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 92367298560024) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 1117009263874179144) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343)) (node (lf 3424585) (lf 882806686598234160) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 1062960569982206000) (lf 1335431)) (node (lf 127005338443943) (lf 116553870163992) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834460741651) (lf 9150666037728258162766) (lf 47834460741651) (lf 47834460741651)) (node (lf 132507192107241) (lf 1044909887320260616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 3539327) (lf 129755526299716) (lf 2885787659)) (node (lf 96218744414351) (lf 117653516124188) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 860288693293219852) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 7453151215494289850380) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 131954482479176) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 8265069178910537269288) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 882798991828877354) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 891794094777827348) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875817996) (lf 1080943082922901520) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 963870381587365942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 945866978798223434) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424553) (lf 15570108452) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 7231952437086679138354) (lf 2483200005)) (node (lf 26940786663433) (lf 1117005965339246616) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929188018558074372242) (lf 1008923972597448790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 945830694041813000) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 95668450738200) (lf 8707854103567829532742) (lf 1155085)) (node (lf 1466419) (lf 1117010363385823260) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 1098983321835044876) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410180968632) (lf 93467883945996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46731190542357) (lf 1008885487810838544) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357163397146) (lf 8855446054063609479208) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7047258181) (lf 111063492804656) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 120956211920916) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 8855446040869469945872) (lf 1564833) (lf 1564833)) (node (lf 58829979607051) (lf 8855446061760190873654) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040960235) (lf 1062964973599031378) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 97867675353126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 8707908135768241799218) (lf 4765048839)) (node (lf 101716168335497) (lf 1117024657037197336) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785989) (lf 1564767) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 8707691939896383438856) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301723143) (lf 819747502097350696) (lf 129757136912476) (lf 5301723143)) (node (lf 16443138197) (lf 7895990182247599030312) (lf 16443138197) (lf 16443138197)) (node (lf 68725718556701) (lf 12819005460) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675347548) (lf 7453367388276404027404) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159251) (lf 7600815242275805528080) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 1080959575597203502) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 97859890708516) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 136347495137304) (lf 2214797329) (lf 2214797329)) (node (lf 7315480589) (lf 1117012562409111610) (lf 7315480589) (lf 7315480589)) (node (lf 16175177963) (lf 1099008064269221996) (lf 16175177963) (lf 16175177963)) (node (lf 3178821) (lf 107763548586026) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 127555697705016) (lf 40133852209157)) (node (lf 15771984011) (lf 95661404307484) (lf 15771984011) (lf 15771984011)) (node (lf 1761367) (lf 945860934235734024) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560235080896750436360) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 1080959579020197934) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 927833887450021928) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 111063492804644) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 134149814779916) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345582600) (lf 8855220860888101011472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 47834058006599) (lf 954858786836348974) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 990899676537126980) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 12348489764) (lf 3359007) (lf 3359007))) (node (node (lf 1315073083908046852) (lf 954858784151683096) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13893165199) (lf 117656066375752) (lf 13893165199) (lf 13893165199)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 12348489776) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p40924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42042ab90650006006c00983d922ae3b628adc5210a3e1114226916ca29f093410147a18f423dfa8a1c5210a360e723d0c5d300060ffc2bf855b22b6000c83980b11db200ec05d8fdd0b6e15fc2e983ff0ab607c404e80130a7214848b1878f0e7a1d8c1f3907d06ea111422f846d20f23cb408f91430289000e1ff90830a72148c290851d00063dfc0f8914f20ca155c0249081005a4614796803f23261e847e08563231e1e243c787330e7a21248ba918386b616d428c47a187fe420c00185230a423dfc8a79065009200b48c991830f4145d68ba9072a32718c43199079026a41028c3c6d508ae19723d0cf7f230a3cb401f83ff2106000c0f88539040a1e2439988490f421e3c39e85230a42453c8328049005a155c840851b1ad6461c7ee85b7232641cc1ad80a90a3209dc2b0828f20da08c41cf8375086245428c9c5390a4214748bad17507a1461e0018f7f229e41942ab9081230a3cb401f81f10a7208143c587370f56148c28e8fff0c22464c8c382bca32701248c4c0f7012546167bf83ff2106000c2918521229e4194024802d0252410431981190a72155c8409189040204ac83c9185088a0dd2100c1f1040146268c18f7ea2c307c48b0518586ba1e243c787330e7a205c43784290cba125436a907d08da13a28a7c3ff2106148428e91850f121ccc40b9189008a011c76c8f2d07b20f8c22c907320fa453c1e85189a30a1e443a087e51efe010c1ab800307fe420c29c85230a42146c01691151e5a11641b783a320da024c1ce811107ee3b641ec9072a22b04643c887410fca1e24399881706ae0ffc8418539025204ac82090790c661134213836f08fe44528c2d1851efd4456290851b07460e7c8364003a3123dfc01d8ed900060a147ee4003a3123dfc0338fc10476463484081f300d241b42b080531ffe0a4488a8002a31b155c7bf804320c946268c4918d1efd464643a885ca31b019c7e081f30a7246328c7c1f30a723dfc8c6c23b040946267bf805300d241b43c487330f2a019c7e081f30ac208ec10b918923173f741488ffea3131474291806920da15840338fc10f121ccc3ca805303e608ec10b9187851e0a0a8c2c0430a7246121ffd1871efe1564832804303e21554840853907fe460c10251878ab241942aa9181210146161019183849a3ffa8c0c3d707ca45e683980b11db10ffe3c487330fd2156483283570aa241fc290851d22f23cb41ff83d707ca41cc76c804b019a044472d83cf22ff0fbc1fb906d0ac2016c1c743ff8ab241942a8907f0a46148428d8d671ad60e8c1d4906d1cb601a41ce804707fe00b48968115012545e63c887410fca1564832917922fb0f5c839517b808a455a8bcc55920ca148428e917b22f20f428bdcf7f0ab2419402183570aa241fc29c85210a360dbc1d183a920da396c1fb8069073945e6227845522ed45d68ba845708a245de83e849d20f145d640e886f229e197436a907ca2e71cf4437865ca2e31a440b38310a2df07c4103516da0f245ae24e8440a2d3396c07f8ffea2cf18242085165a0da0fdc1ce51639efe458601d8206a2bf0f7c76c515b9efe456c79685572102009c009837508da0f6c83e515b8aae42042da835b0ab2420c29c809d002607c41af8d69007e456c76c80af1fba0dd422291530f121e3c399873d0e621e843b1827907b641f422f914b20f2061c08f8746a2bb18447ff515b8aae0f7c84051598036004c04947fd8ffa220c3c451578222024a3a4c023002605323a3c1450286003c0eb8153033e1dcc3ba87490e8e1dfc3b581b700aa05f28aac451023e05128a9c54b040d45463488167091d453e24a849d20f245361ae8631023e10a28a5c1f1088a117c83c811f040e45260a291478f1e45164308762a28700ec0f884451ad2065c0ca819320fa11ac22f908320f20d74318811f040e1e243c787330e7a1cc43d088170ec621bc00782770852050c32e815301ba1b0c24d81b71066222c3c051418d4e1ab4388513f809a0dda89ec1570cea44ee0be91398d4644de3b7884510fd44d62fd82aa8137055433b82f90d461ee444b88768133026c0088098a2630d8c89851338ae20984180806f045d44c62e780bb079d44be29b86070c7a1c42896c127024a074a895c7af110621b288fd11f0f2944a61af83f706ee14741e75127868a0aa23cec4fb0c0a100a3a2c7450f391fc641c87f090c7225c431512591061ff2891c7330fd144863f4911f9106214a238c35f08e13d6e2db85b51eb5001e44187a08007001c00185b704ed44761ed900aa2371cf440e51198ac20e3a88bc73710a91fae2a991108f671cf43d947b18e6e1faa3cbc797110a1ec288ad10f042d444e4428796a2230d7c1bb44718ab211c41bd42a5868a0a92401c7411005443e3cb88850f4544364418794a21721043adc8690eb544260b081650059441e0b1815f0059441606a82b10211440e039822ea2031f1444b8886a1ff023c048802ca1fb1c0437e827b05512406480907707ca418a480c3df07b241aa45ac3a3075239ba101c1f1040522be4578901056222d287dc2b3057625c2457c2b3057622ba87cc06b00de074a87bc2b30576260287ac04d06f543ce87990f5006200d474b50f5a1e637d401d8de0a1e700cc01c803f1bc543c68788efd07c6437a878c3e507c23be2877c1e9069d) (q (ReplayFast.packedGroup 6 0x124627c8490891f13e4247430d86860c32188c343062143f607590fc85a707f4169428383f60a0a1d0c36107410e761b0839c87330d841cc439b86c20e6a1e7c363079d0f461b183d088830d94220448b89f2122a246c4f90919142e27a850a897313dc25c44b589ee12d2259c4f7096512de27b84b6a3d70d848f5515189f245428b8c34322e147fe02687eaa26707e48994471809e11c28fec17923f720fc3b6c87b0ed90aa6114822f0aea0aa23c0c781036d47e6020836e8f3f21ec3cf482d908a20b23ddc87b0f7547de2fd862ca3eb020471c51f38cb60dbc3f28870a3e304748e051ef8eca21c28f6c5790ae21ada151c7110546074a8f5c0730af60e828f4c0ef01d600b21b7c35706dd479e29480210459479627687270a01478e39384d3027e47348b291dca3c34784228844d1e61478679e8459213146ce8d989e906362bb28d9c321236510fe1b2843ea3bf0d140739134a3bb076c8edc1870339476607181d2a3af153c2d551d583ba211c0ce877d8fba1df28e2c1e92389140e276850286f301241bc51d38ae216aa8e8c5f70bea14da8e7c83f10f321ec43c51cd89da0774269850093cb0c8c192831d13c9472e2b885a69de70f5c1f28ef2a3830d5c020814323460dba21fc64b087d2be657c91c0887f04d421f51c9946a02044d051c7818a250a8e2c4ed0e4e140442a8350a3870d8c2e785368f4f16dc04f851904ee21443e787a695f30c8418d8af8a383285c18c89f4a37f04ac22051bd80ce08ba8ddc5790aea1c42163c1f7058d46e62278e62a36f0d94095843ea36b0d9421f51b38632283242bc8570ea320e43a8486383f215c411547a990c61ea28d8c0d505350aae1a282aaa35f14fc2c951ad854e3c0e30185ff0a6d09e60fa809f04f13bbe777909d074e423a777c3a9074a42da772ced902e63a8276fcedf1dca3b8c1eb8f029dcb3b7c77783d51dc93bc61d4853f06dd3bbe1ed8edf9de23bbc1f08edea3572dbc15889a0a3531c0c37c86bca14b0f741ec90a4a34f07d405482788fcb20e43f251a5823e00fc2289153103b451c0a1476590721d92102c54b03e2207440b886111061e3c4368205064e196a8d1c7e70ecf1f3c3b351a187c20f8c6f8519f8a4a149c367519d8a3a147c36751038af6440a8cdd0df07ae0f7c84d90f51df146662f682b501aa0a628cbc71b069d46562a385b703ea027c8b082772327001c3c4518f8d561acc388518d815209da3d7c8830f5d46168c2854b0a8e42b28c2cf8d0a863e3a8c1c24b047e3d3a8c0cf6304723eca8bfc135088545e61ff87e0a2ef0d8403680f307410b46016910705a20c428bac0b1079945ae44b87a89e2b3c3411c8f14a2cb20f43bac88b0ee908b60fc822ca2bb02c41e7510383f2440a8adc5cb079e0f2c01286cb0a6d455e0d78106a297062424d504181620f4242ec6cb086612d242ac7d91087211442147e983d20d4a3cac04b225a00b21bbc04f06ed1d8e22c811d02891d3e2a082048e8f15a402f83908e8302dc295852505051cf611c873984061cde04587338f160ffe442874e840f044404a40038a72000c83f85531efe41940f88043040e000c83f855320ca153c84087910e821f941eb90732302000c83f855320ca153c84083e51db20ffc72d80450d7f044406643ff800641fc2a9906506ae3dfc02185512106148428e915b074a45aa001c5390006396c8b28f7f03e2094c39c8fc107fe41948b687330f2a08141d4878b0e6e1d3c42a86be87ff155c84080031cb61ce47e080590ac63dfc12981f107fe45948ab9073210614e4291851f04061e243998795109208648c182eb0c66464c16990408e73000c72d8f7f04a645948ab90730a721fa42ab90810b6a080c3c6873910ba1cf48ae85dc8e7b000c72d8f7f04a6459429c87e90aae4204101878f0e7a1d8c3c48733102e1cc48ab907307fe420c29083df1db201341428fdd01520dd422281f106b635a436a907d08be11b483c8f2d0c62047c8a583df0e8e06242145115892a13a23f4c0031cb63dfc12981f122ca14e410280031cb641941d483ff22ca455c839835b210614e43c887410fca0dbc1ec844508b21fa476c8f2d00e6012c88a814c8fd3000c72d8f7f04a6459429c916d0e661fa28b6c1f10f1208123f4c0031cb641b402d85610afe41941d483ff1efe094c0f886bb22ca455c839835b210614e43f48849223209c458d8b19076e194428c46bf83e6158c1238059042e022c2c882b51ffd1aee35f86fb0d75459601a8f7ea2af455c290851d22ca0d648b5d06d07ee0f3a8b2d1570006396c29c85210a3a3dfc12983cf04061e2439987e922fe0fdc1d3906ca2c7209c44b8768a2b714e4290851d06de114c226917707a1455e0018e5b07fe420c29c802301623b64018915720ca0d5c1d4916506de458c8ad907ca2cb000c72d80b11db200c429c87e50e821e447bf82530405455e0018e5b01623b6401880bb1fba07d4011801b07fe420c29c85210a36155c7bf908104a616dc10187890e6621241f3907d22ae41e41ae86310a3215848b251578a42147c22f916a8f43448c3ef400380061e84840855720ca458c8ab907ca2c70f8c1ea9178a2af14e43d09081231a3dfc7ff914f0f221d043f2855720ca0d5c001802300360ffc84185210a36455c839915b06de0e8c8b251578f42) (ReplayFast.packedGroup 6 0x5d2976c43508e94b5630292d4a5d7072c18a52e9810605f2973c6c30db94b9615a86188f7b05f43b787bca487490c0d152e3a59e0672970c4d509c22b2a96fc04701254b764088840a5b713440f1916ca5b3059c248516d8a0245b436d51838e32460a96bd1e905554b5607982aaa4e719fc17b480fa4e6203a969c6c50d862f7a968d23d033d4b3e3bd87caa47f061c362923f033d4b363b6874aa59748f436d52c984f6449a963c7c50e860cf40a782bf06214b163e787caa583086c15382a50e124b02961c21b05564b060e58312a57f10b48a851f381e647ca95ed1170fc14aee8b68500a57301241ba52b78eda1f541a952b58aee0e7a959c775033d482e90583f2a5630d44957c19f255b1dec3ec526981ae041a3d9d26906dd1cee0a98151058e1ecc39d52ab82aa05f2954c83310194a9e7648ec307aa3b12952c80b07e54a8e1ec900ea5431a24388529f876a4a762f883f28c8b1914388529b8b264a6688b878aa52f1f6494ac8430a054a4e94983e307ba401a949d00b07b24072948c5cd05054a3e398928d8f1245ba3afc0d50bda1d7a945c187033d4a2638d8350a417482c0835287907e0ebe3fb83aea50b03541588106a5071c642805281830e1b1419f527f8ab20dea93ec71b24f70d4493cc6dd24ef21843e952758ff22102939c8290905187606781af0c3949c60f3808324df140c8fd817ca4db01341ba526b80ee0824135524b835e492a934c7930fcd499e8b58756a4cb1b241da849aa4c70d3c930d20f02f9497e8838312a4bb03841fa525b827e05e292cc5e10a6d495e06580c90059495625c84b7085a13aa929c67f02ba120a928c18709b2077441e8775018a067a927c2b101aa492a926c04b0199492e1a8921f020d49262f682b32446491e4358618a48b176c38b84e103121b0c1da86dd2452126a921c7770eda05e2920c7750f0148fe36e923d8efa224a91dc283051948e6139828ca46f019c1165157a2ae067a91ac571045948ce2ab8372a463055c0be522f8af60e7a916c189099a48ae361849aa4531f3c4485227827e0672912c70909211b9e3b888368c3b0cfc13991268c2f18743738616a447076c910c72506a1487e3ae87d8a43b039c893521b8e4e0d4290cc0e72411485e433861aa41b1c9c9065215833e484e8b2850090d71f6c435521183d6142a907c76f0fb1483619090eea417202c3ab52098bf6449a8f9c605224d0a6e2f8829aa35b15c48de51a58ade16aa8c6c55306e5461e88d87e289331b0c24c51838a02460636e916d90c220f23c1c7e50f05456e3a1883aa2a7018c03281d2a29f06dc426475f820e18643af886aa29715248f951198d8621ba882c0d70211429638c84d90a013bc607582a495f317ec153489f8f9a211a44ec6db0a861b7244dc54922d90a8e1a282a28f4f07d43d342d186860b4244cc5550bc50aa60fc82a8912f0d148d6473d806a1cf244ad1832301222e2a1918681370c7c04d488987be4292442c0371de1220e4f28af890f707c48d248758b7a4632437c4ef229521a61ac9118908b00fc8a9474f83e21d3a41cc36322b51d8e0208762840f011410348358a82453a0ffc1f103fd09de0fa827687830d6c1e047dd83ca44121c5c35907150e461ac8390843307cc10c421583e6085210bc1f3042d084e0f98212859307dc16442c583ee0b12213c35d084d0e361ac838c871f0d641c7439386b20e4a211c35d084510ae1ae842a884b0d74212449b89de126a1f9c4f307e51dfe3ee877e8fb71f743ed47cd8fba1f323dfc7dd0f7d1dc63ee87708ebf1f743af41b7908a06da3bdc8450ef5202642288089027211440947cf908a20d23aec8450eb91dbe422876e801f1f3c00747938f9e1e4a3dbc7cf0f6d1cfe41c873e8eab20e43aa481f9072207a030c86900c1219e4348866902321a440847f990d21fe2411c87b104520a643d88288fef21ec3fb486191162222419c88b1065201e44588068f8f222c3e3484b912e212a3a1c8970e8520c644b8830904f225c413480b912e202a3e2c8970f891ee644b87b890bf218443747c190c21f023ffc8750ffd1eb643a87ac8ea721d43a945f3910a17ca3d5c8850f551e1e44187868e63220c39848179106205a37bc89b0ded214644f86f6909f226437b484d913a1bda425c8950ded17ce42f85f28a33213428c4849909614623c3c8490a311e1642885188f07213c28c41b78f0a06da3bfc787036d1d2e3c181b68e871dfc0db40618e960182007c743001d1cfe39f800e8e771cec00747358e6a003a398c731001d481e027846d06f512662778498890313c4240448389e2120a1f8c4f307e10fd627983f488530d74214450189da140227fc4ed09fd48160f491e486f30d7c1bc51bd83f246f287ac35f21e9470e0fd91c2a37f0d948df47e98e4e1fa28d3c5bd234d45d61b19174a2ff192c8bf504186c64102901c54722c148060349142a2bb0d8c8ae474786b21d1a1bbc35f06ed44fe1af913e90bb13dc42e5135868a44d2153c345054d100e27d8402896313dc258437586be0dd21bdc35f06f50dce1af837287a70d8c1e943cd86c60f321e5c36307950c3e1a1830e86270d0c189431586860c5221dc365087508be0fc822e845707e4115423183f208c2221c365088510f61b2843c845307e4114439f86c20e7a249c4f90925))) (q (ReplayFast.packedGroup 6 0x354416e8d9a99cf0d0c6c08d0f1bba376c6ad80432732190416982df1b760b6400a81190046339c6b7844f22de1e443b2814307ca05cc65b80cd0222322a643cc871b8d33fe0578282990f4fbc67f8d7b1b9a010c68593b907ae34fc9f48c870b6e31bc9b38d1b0c22348c1d1823327be45ba643c3d71a7e21243178639190d34fe0218d0b277231f46c59367074608cc69f4c8786860d149f88233045208ac9b3801b0a4a31fc1e8849d07c2321a9f8c04327720d0c1a293f718f631fc1d182030f221f941b783e107ca111464393f118c94fde0218d0b27720d0c1a2806704621494101878b222e4fdc3088d4107c20f946a393a319354fde2c893f587463642424c3d700860d5c68581f710921e143d8879327e608cc3a753f3a7720d0c1a2822904564d9c029801b0a4a31ec63e83cf07460fbc4344d0ba7720d0c1a2855d0ac208c40338c7a99ff4fbc9dc8343068a33d46368cfb1a2634441d1936700ce15841198cf104621844293859110a6342c1eb8cfe9a170d5c0fb93e919da16dc6858786a7df07dc9dc8343068a4fbc1198253045208ac67a8cfb1a263444029801b0a4a149c2ae835707520a0c67685b707ae33fc1e783ef10d21ec44248d0b8c72342c68153efa7a64fbc6834d0b86860d141f083e51a16325423093f1893a02c422083d1003a1494118520b806e0f941eb920aa7df4fbc6bd47e7806a1f9a9f7c0351b9a4fb61f283d70e9e482e2b083a700b61e243c8878b22461d4488b8869011a022c2c881df01ae1844305920aa7d700d43c4874ea7d30d149f3c5cf01760a0a69fc2030f1634fc88b93c38c2216423f3d3c30fcd4f969e08426a7c715841ac93e6a77f34549dc93bf0a72154c2ac8557068a0d0c28d822b046608c4033851d00360a0c28f801d05a64f8c0298dc71b220d141418d291a0e0e9c01a8dd303ea15841ac93e50e9e1e249f3d1230f0e21a42de85b707de0f3c6d653e58c6635529f1cc8f191a31ec6458c6d18de31cc2db83590ac207c4319878727c31e2410053dfa53216429edc5b70f0d4efe9df93daa7bb08c40089110a7b74db464153bfa77e34529e1c7930e9d4efe03b93b906860d141bb913f222200440098015005e08a411882330a4a149c2b8828305a64efc6e38d911a0e337c6948d5506b2016c0f88541013e04749e153d98a4a0f3a9ebc2530e9d4f5629382d2a537150494d874ea7a74ee46c853d1806a1d3a9e7c54b04054f2638083430e164f229e6c4f301c206da9e5c31d12694f26199866b0d694dfe08e937ea2cf0fbc07b9166a78f1e243c887310eca030c0a253bf868a0a0c65b8ca518ca32549df83a700b60f3c3a783ef278b1e248918868a7874ef410153c1903e1e429dfccb71922329464e8ca918ca325464c835903ee047402d80a90e9e4ef639f8790a7770b4c17453b986860d149dbc57b00e608c29dacd671ba61a6c6e353b386860d141e583cd0a4a006c11853b18b8641029d7c55306ed4eb604993ab803603329d4c3f722614e9e3d9916ea74b15841c553a3893a41029d0c069073d4e7e40e916ea73715649cd539d8c7e19ba9cdc46b21e94e661a19397826a192c16953958b86178a9c9c55321e94e463b981a0a71f02fc91c538da32217729c5c49d09d14e16319811d270a0b1c3da87af0eca21b49c4c143270f0c9432d5385863a0c6c9c1c14323de196a3a9c7530f194e060cb8144a6ff050c8a3874ea6fb0e9c2b0805b07214dee01f8143228e080a9bcc3a30ac246ba9bbc56f073d4dd6380870b0d714dce8b793718cb64dbe42f878ea6db0124888536b8c66196a1bcc55306f14da6380870b0d694d9e1a1834526cb019c11452e58bda4b929b1c6c510954d863ed8850a6bf07ec0fc82a6a6bb1ca42d1862c8c8b1924322535b8d8a1b72964c02d23d24b229acc03f03fd4d5e06281d9033d4d562ac913ea6a7449c155827d043e14da9a8c50b0df612429a7c5c50bc54a76070929ca69b0f94798534b8df61c2431653498cea055c2415347811a4d163998202a2db1c648b653438e561ae29a0c0e301ca00b299fd21f06a506160618185033d4cf60c3933b8d8a0cf299cc68f06294cde0f38502a66b19fc0ae82f8a66713640cf533182ae19d4240532f89c248fa996c7930f094cae531923f14494ca681c8e9104963ea2993c24f1ed94c9699293271f06092c801532784b2094c7b053259c7239741268e14a64713649409321913e14023dfc50321e21efc423531fa20e00b41658310a63b44242484795815e07ec3ca531b899a131c61650f1863e055476fc67705f1222676f888921e2424a8ccc1870d8a466298cc58d01354c5e2c38b48a62b059c24949e189822782867c6750d3d425676f8889212a0f948675313826604bc0e95311886a139a987cb09168e4a0453b530da1923bf41ec909ea617135426b84bf158d4c260248096a60f10b4245530589aa135c4f0530388061032980c42d08f14bfe878909aa5fb135426b84cf157149be0f1926ea5f71b143618bdca5f3020c955527382ba49ca97bc33f25eb1f1c3e9521b83d2486a8ccc7c5067d16be0f291990e4a45ac3e883528b5b16b428d85aea2af07643ae877b22ad4bce077822505554bc6216848ea2b713b40ab915b0a054bbe0c381d925de066407d80ff0e961db40ba52ef8eee1dcc3b6874301fa) (q (ReplayFast.packedGroup 6 0x1164688917906dd31a66348c8302e6337a634c5490086080c3c887510eca325407b808918d211640a1811d023e31cc9cc8c7e992b152402182030f221d4464180cd0f05321e67a8c771a7233442a5803502e6080c3c88751011203dc07f80cd194120ae4158d7a98f7170c63ac54f0c4e178a415c54906860d142b88231003a006c029801110c608cc13193b90ca620ac06680f719061ea444dc037113520ae2a4882b19f633c46368c95006e0e9407f889b86de45e4045482b8a92010c10187910fca0dbc64187a9874a36423c1c08d01120e9469e80ff1949194e222814c8773189c2d243b786860d1443182611acd0e468b987ee8717030c3984159a77e05641c585410a7e33d21c5cd810a9a343a0accdc71a2a4efc683838b27721c041a1870b068a056434a83b70d6e15541dc83911ae61ea46a783a70a4a31dc033823087230ee49dc8343068a010c101889b0f16445c329807707221574138822a8ca74ee41a183451a1631ec2c780670c12366411843b984660944129936718e90ede68a869527720d0c1a28783066208ac2ae83b70722094c641439180860e421dbc3451a2a0d0c198822b0a361e0c9df93b91ae631dc12983a70f510e46101889b0f1631ec88b83a9235d056668a93bf1a0e07c40ac83b906ae010c64382030f121e443c591230ea21f9488b8d63075222142228459089a366c8f891af0b22194c3c385e725ca016c688838f0722022c1db80d726620fcc408c81110554b9668a93b905c2334a8f8d3b906860d148f84d9ba7720d0c1a28d9b23e315742b0823119a6376e008801d0299366e1d4864f1b1b4ed48d74d638716341c0218c8704061e2c88b93b906860d146858c8300ce1e0c118851b0a4a358c30485e29ac7163c2c8869b0746358a643c04306ae07c41a183450466094c114822b26ce321c685801b0a4a31cc141863318de45bc3c491230f0e16f49f94d4fa77235cc2b082010bc61e2c30491170b1d056668a93bf02b235ec9dc93f482b334549df8d07071605642228d4f00864e9a6a7d3bf1a2a36242aa87a90466094c9b38c768f5334549dc93bf1ae615840f885d306860d1410087890f221e2c0038751222e164c2c886090e3a178c29285c30b8a08c46ba8d1d00a6019c43a8c770bda00d43d4808a82b334546838d4f02b221646c5c7930401353e1a1823304a2094c9b3833318e905660ac83b89a7f1554337852d0bc50ee69df8d7a82b334549df8d0707164ee402182030f221f941b781591b360ee41738cd287731554227939d1b19056668a93bf1a0e010c1c582030f221f941b7878922460d5c0f88343068a158444d85910c12353c2278d3f062e05640298dd682b31c741c783910bd619d4867887f105a204c24081b302b20fcc1dc873e9a7f182468a93bf07160d0c1a28dab1a7d353e68a93bf0716341c44d85610086080c3c887510f12448c6c58cdf0c120d0c1a28d4f00ce375e1188dab8a36366629285e29b2f0d0c09482d29a9f353c6474d8b8e3a016c688808b0722077c1928157219e356e89b81788f530ad497287a9236135462e1915c9a9f15541a1834505ca19bc2938d3f845608c403382709a6b1554337443b893a10ea68dc45923e1226e021889b0405344602d808c996f323c34d8c74909300fc0b9824f268d1e0e12f936687170e2c9dc87831ae6360467a8d850ac2212463b83a704a600d469a820290934ee46b9856126ce097c1198d391abe184434d82010fcf4a642c7478387161e0c9e98dc71092344402187e7191a4d9c12f82331ae2080c34d889b8f16445c9bc47e780860e8c2b0863303ee0d5c02d825327d61f9c891878706de0e3c229844d07de0edc6eb8dbf1b5a12749d948499b8e341c3198343068a226c1198253045208ac9b38849003614942db828318dd1e0e1c593b90f06365c6878ddb1ab6010c9cc8c871b7608cc22682030f221f941b783e5074a0f5c65b8c8b1b56340e022811119e702c4066478386ae4ee43c18cfb1aa236640f880432732321c6c682330c62113410187890f221e3c3f2885f110a19746858ced8bae1e1a3c1c3a319e64e6464382330f0634446df8043089a339e3d982028f07321c1199399074615841ab8343068a226c6818631089a339c11885250a4e0b4c011812905063304676804103ea16dc3c1836e99cf0e8c1ab8343068a014c00d801d00ce0b4c636852d110a0a0c3ef8ced03ea4f8a643c343068a08a4115801d27a9226e02181f1074615841ab820311361e443c587e5222e0dbc9bc85910ca617562ea878687174ee41a18345190e339c68d8cf30716007403382d30a4e19041158d891b36323c6898ddf046600dc9f6438b99e60d0c1a28229046208cc2ae838b19ea36141008d358f16445c2c88d238c2234e21c5c343068a08c429382d3025208a41199399277234d41c58cfb1b1a348c6694d359a2236fc6748d2380861d3c22787b287170d0c1a282310a4e0b4c09480230aba1494114823327320e2c6818cc1089e01041b787e1222e16443088cf087170d5c0f880430e9e1e243c8878b2416448c3f2911707ae0dbc2c88d3f0baa0f3c9f8878707de10741c54cf3a7720d0c1a28d4f1aa233cc6ae80431a4608a4119874f046615843c591170b22184469a4d238086019c639825327d9346e68d8d8905ba353a68dd3b90746) (ReplayFast.packedGroup 6 0x45bc6988789102e0f5c1f08d2518e634b263bc633058e0b2432e865b05da0bd494086d30d4621e43e445679aaa31dc2a6804306ae05640f98567023a31f411d856326fe080c3c487910f1e1ebc3b287e510be051444281d713ca18cc32e865b0f0e0b2427087150b6e48fa4f2cc8f13ca317263ecc770ace31f46ee811d18ee15340218159068a45bc3c8878d05161d943f287ad1bbe3534174814306de08d41488b7f15ba176c13282bd0106323a63ec54d008605640f9884518b718cc08e87890f221e3c3d7876510be0b1c16487630286197432d82ed05ea0cd40eb84e10e2a067c35188790eed159e2a6804306ae05640f9834518b633ac319828b22de33a4664878f0f2616dc148885f0f0a2d6c32e85670aca0cd419b8a8307c21b4c425939098ef31dc1eb8c8698ef31dc2a680431aa6335c08e916f0f221d9417181431aca05cc63e8c8b8222317263bcc77190f0a2c6ae815906860d146a58291169e0b8c1768d7098ef31dc6658c7f0f12205c1f08ce309d2125424e8cdb18df048c6374c7f8a9a010c8b74c778a9a010c171916f0f12205c1f08c7318ed1e0e2b7878298ef05641a183451ab235b41768b4f0522351a639c4e9092a12746da811f1aaa31be31c842898d30a446a14c658e421a7c1a98c618fb622023dbc2c90f6e1e1262cc72106a51e0e1fb83988dcf1ebc16342d98a3a14b4337426d842a1454163408d811a341a052d10d042d0236046854d1af502369cc81590686023416d8d7b00861b9c1368cad1922047c22780a5197e190416c82d3193e005400e823704061e443b2814302e6024c63240a59af60b6c04686e704da32449cc8cad089e047c62c80430c621e0c10180a50f221e3c3b2885f27111e0e0ac8235193509b69cc815919be09b46dd878318c208d46a44c61889e047c6308043040602943c88765028605cc62e8c8a8f074e646dd844f023e010c0ac83431bba190416c82d31ade005400e823704061e443b2814302e6024c645426d84da1a543c1834310de0b4c3208dd28f07010c9cc834308b21e0c101878f10be196c317886f05a51e0e021815903e608d411b8783108909b616a815904120d0c43782d30a4e147c1368c5d808a4eb2437c01500460332109c2390405002600482128dcf0b6c66f815910de08dc07b8d7b0086080c3c8878f0eca1d4442f86e7195e31746344c6d889e36d2634c159008603dc11b82030f221d443738c6898bb4e6422c811118fe047c318938890df35ec16d808d10de337c6b3939905b2010c6e98c5f1b6a029605282028773153c1dc486f82b208d46648159046a21bc6a682d91a6d21be0ac823500864e648b787839a823174052c63108a2047c1ae815903e61e243c8878f102e1d9442f8427085245540a1865b0cba19d40ab86c3099a06240eb87150d4644f443f80590f9e06dc39880a509351b9e02c817301110eee18e832513f109b613385aa811b4e6415f81590476158c136804307760b7c6cb862f05ae1d3c3c4878f0f16443442f91170f061b9c43780590752086404682168dcf05642b1857f0dce3632437cc7f191e32dc415c44d0cb51e0e6568cbf0f06327a373c3a30afe056410482690dcd1e0e22687598d36196a373c111008e02540348d908777337c136804306ae05642b1823b273207cc3a787890f221e3c3b287e510be1d6422c88851b6a205c08f863122aa050c3c384270852196c32e81d702ae0eec36184cb10de1a6c373817c8eb3010c0ac823b0e9e1e443f283570afe4e6410483430eb232b465f844f0c8222141698c65002a007416c8269012d1d66021815904761d3c3c887e506ae4e643ac8c6d27d220ac637844f110a1e0a637cd9d07ae36fa3c1c343068a02bc141852d05a6007400a857f02b208243c180cd012e279416c826898db0d5c9cc83431a4e34cc2278641110a0b4c637801500461afa3acc04302b208ec3a793991b6a1e443f2835702b2158c1a1811f089e22143ac82d3002a008c0668c6985ba27960888c8e8eb318bc320835702b207cc3c488170f0e10a42db85bd092a377c9d88db284db056411d820119421e243c6878b000e44343d6911704da31dc4f28d851a4605642b1823b0b1e1d6416e8d8893cb01144158d1d13ca34e40ac856304760a4410b82bd00a646224f2c82b1a3a05642b1823b03e6182469c8291042e21d4088805f1aea35cc1fb841084db1e248868ca102b2158c11d8059042e09b46c2882b1a3a0a4469c482b868a171467f426d82b208ec2b180770f16445c1368d230b1d09b62bf815904120d0c3ac8d8905b209b44f28d5e8eb31a6c16a8d5e811b1e2c88b87910ea2022c04685910b260ad406a81df02aa0c7c33b810705ee1eec3ac47a98116215c2c846538ac216421dbc63f2369056668a8343068a4efc0ac886304c620ac1db8d7b0ca6010c01b8c6c8ca7194c1738d128ca715341a1834510c608cc10187910fca194a3c1c34527d20a0c63e85c507ae3232329c65306860d1443182631905194e9dc87a906860d142b88231003a0044329836e876f0edc6bd8343068a218c13185710462006c029801104664ee46838cdf0f0605cc64147838086153410187910ea2320c3c1808901ee0332415c3b706860d142b882310036014c00888630466098c9dc882b190e15246348cfb18da33041d2803702e6)))) (q (q (ReplayFast.packedGroup 6 0x38640618cda82430e241ef8e6c81bb1e244228cd280c3334c06e82bf005e013c02484450b9e170c2d8863106ba07c42a5806122de047c09087890f1e31ac7058df7000e1e1c42f919504f2197432d85ef0d8a1c54339884f0f8e0cf206ec049009e334c0308123023e37ea030c4450a96004401780490c62170c2e7916f0f1e217c32d865d0e2a07c42d8835d0f121e1c40b85250852109c277847f0d860e7c6758e310cf607c404f91950e6217bc0ad80dd041e0e2403086f699d738d4739809f07121cc2674c6270bc614942e085bf231e0ee2671c56f0739336e8a49202903f0e7c70047b5903e1ed265fccbf19a301240278e04997f3254669802f03e232fc6688049032e3a0a668c1f1108a1144318811f19a1335e2e183ce99a7012470d4cd18f12205c88a8428999b07c44224cbfa2aa45143c78844996f173c1e84cada532080a64ac0491d111d860268049009e00bc00985590aae0dc42a980c10ec211447448013005e1d842288eff002600bc3b08451192a3e8a64dc2591ee13256009802f0ec2325422890e6992b004c017876108a24394129853904061e2489184510a3a21c41e783ef071e32da438c3df21951d867a08e051d421d8428e85391e223cdc1e7825304061e2489183ef071e0fdc799476187be3d0a28cc25327a1030628f851d0a72146c0178015002600441ae8419192a030428c87611d4e3a5c75481f10c624f5c3c49123102e326c74f85b50f0e158474e839f08fe21c474c915105a5326e1e883cf092a0fbc211838f08fe0e7c74e47618ec23d0a438c2530c62048c9f293d08ec3147429c851b1e22094c101878922461d841ef8f3b079e0fdc1f7838f1e691d863b0886d87be3cda3b0c63104a6080c3c4881722460f441e7849507de10a4211800b08fe0e7c6568f328a3314e47058df51c1a378431892030f121e3c40b885f0cba196c36a869b1c0e37f416a8dfb222a31ba060c51d005e004c00880c10a32386c318811f0ec23244214849507a237a424b84e91bd91d867438631023e480c3c4878f102e217c214888b092a13a474145198c62047c28e8539197e21b428c825304061e243c888170eca10a48aa8495032e0f4427490df0b070f7c86245198c62047c28e85390a360d747d0858303ee14643b2881f22aa326c02d80c30e7d160e28e858310321ec41ef8f75079e0fdc1f78f73071f15841d3805b071d160e214849507a20f7c7ba45198a321d8440b8cd08a3321c4318865b0d2e1a6c7d0865d023e0d748aa8143032a05ac666911b1eee1ed40fb82c719a6160c2eb851899a71c543cd8cd30ac6016410b8519051e16dc1418f5c99a70be464ec7b90fa20d3a436c539193a21b4123825b0466336c6698cd699b7146c1178cd785aa3d32669c2fb2649326e213847f073e3e42436c51b0a723274318811f19a621b443888170eca109c0a1847f193605cc1cf83a705aa3dea669c5390c62196c34d82d500053346318811f199b10a424a83d119973e84664c3df1f25327608f835d03e2094c64e8202998f0e9c85c4cbf8c62047c759825304061e243c8878f102e1d9442f842922aa197424a84cd197d330617d822e997f13a477c40c181823bfa65dc561074e164a060c0c121cd1cd6889873481833a247d183df005e094c29c82030f221d443c4851f0a3603041d390cb196f31dc85d40c1902e047c12981f1005e0054008835d0832030402d90bb073a0e7c1fb847f22a2109c31c82d3209d030639880c1011532b61d38868994b4a04650c71b25ea0d3a64fc5db17e932763c8876502864f1c03d8c9b9622326616a8270992b3d04872811f0c62438c7cf81f119222114214878f092a217c44584e921b932460f88821191f1e4c422476790421d9c0a14c8d8d224c5263bc51d0a360fdc1ce8c6380360f3a62dc03b006a379a3ccc51122dd159e10b82bd0f5a1e62053c23504050236889878a801335ec683808d014e0ba465782850ace332c0048cc68acf0a146aa804302b2359c1768237023a056410a815918d234a2053cd071af6159c222808d014e32746488c8d0a9a010c0ac8c5b18ee32ea62dc633023a153402181590ba60a1c8b78c9919361e243c8878f18b608d43d7876510be4dfc16487630cba196c0eb8715265d029e6838d7b0ace023414580a693cb1c841a78c610d3d029e142854d00860d5c0ac81f3039a1c2c17180a71996331c6748ceb0b6e18cc8b787890f0e15742b48cd307ae335c05883f7079a4bc41cc40a785c60a142a6804306ae11140ac81f31aaa04746478d3318c6377c8b787890f221d940a2814303ae0f844f2805902d61cc405180a724820612647cdcd0a9a010c0ac8c77a2de18cc08e835703e61e243c8878f0f5e1d9442f87630cba175c3c3856318b631da2b3c5671af51e5e2a5863304060b1c136c7af0f11085613687890406144428682c70f2e0852136d10d0f5e09b22b3cd07011a159c6574c8d85c632fa639c3d7197531b63a187d08acf159c636845519bd31b62b38cdf1b821164639854d008632341018789000e05640f98d43052221d4636938b1b4132360ac8235046e35341718d3680131534021815905c60a2c8b78ccd19d233243c482ed046e16dc1488007221a002413b4c8783b64ac263ec1db0e4a4ac2639c2851a51159e1428567198e0a142a680430516) (q (ReplayFast.packedGroup 6 0x68e989844083433a1c84f83a5217105fe0d081a5034505d60aa817482f705fc0d3817aa3d706b40ce5177a3d645dc1525405873a03bc1525403a7da01cc3028e02a8032e9418d8a32a7ff095c11e8f56a7fb1c8493153fb80de08ba9fcc9f306362bda9fbd08b1cbe0ea483553f58092024a75ccf8d1d720f647cc53f38b0e2b9a964c6770e3e4b229f8cc0f180e2a949f7c4d921dd4a369468f991f1a0f547d353ed80e608b29f5ce0f0482387a9d8c06f2761462670d823f1ea544e633b91392311447e2b18d27223e164264ec72103c232729f2c1e119a54f8e8778a58916b3a1445a8e62a7b7181420653d783d610329eac2dd0ab5334e1a78cd30fa94f4e37e87090d794f46009801b012d4f1e33b8155229d4f0e7cf82411ea54efe89981d2a773019c0328314a21f1c7c3f8c1e30a051e6e88782168e8f1e6c3f88746a767181420853b1860208ba9d6c3df07e54e9e1fe807307394e7670d8f87074a3e4264ecc9d21e14e4637e87090cd2168435b538b8066385a931c1e124c54e269c48f9e8f7321dc44087b90fb60be40d3834ea71318447d0537f80ee05f29b7c1e126294d4e3ed834ea68f47f4281534586fe120a778c3f922623bc2999c1e926294c9e0038874a637072c08b50efa40a215487753158e4e4a5c87752f990ae022a972c69b21cd490e0eb9242a5b74c4c22152d98dfa1c2435a52c99a16140a958c21b06254a9e1fc9130a5134a24281529f8cee1a8a949cf8707ae3e4a946d28d1f120f6c7c2528d87ae0f847ca5289907e19dc669528580d2338a8e7d1cf0a0549ee38e867710cb1854351887910c9499607382a4a49f2104925c8670c2949261508606a1a7434c7c283df1d5d434e1f283d71d6142b60dc81c5022d3c2685690d307b23c22778c6071de20f3a6a0c037075201646938d41011549061fc915ca45f010422c86332295485e034839ca41718cc08e82c8a40704746b851f1856a164266dc03b19b547be9af92c8a3833c0c9a9515b83c6456a3afc2b50ebd0b4629982d08eb314f43ac40618a7601828d7c545241546560ee9332a3271c6496d518983be4be28bfc725249145e60f2924e9c1b15ac70651738076080a8b0c03f040535be29f8d6e8987130c98d45af857616ba8aac0e1253d45260c59264a28f07949424dfd82c637f262dc04318b545160ed9288a14b0774852488586ae221243ac1f510e943be39390eea22b035c0f29197243e040a889d3250492095c70f50cf813e3cee2db82769e6b12741e84d498a7e010c6a44ea98d224b62753c56b0ada1c4274fc55326d93a7633b82f69d3302bc05591269d2f140496e83f49cdb008c00a8113019938d629485210b493846038839a9c1b16fc2a785369c0715cc1ce4e0180da074a6fec221062537ee12a825b264d37de19683310455377e08e8d5e9bbb158c10b4dbfa68a02226ddc4fb01d2074a6d9c1e102f136760ed81e503c224ba6cdc4d31e7d36662fe85369b2b02e425283d09b1b19ac35d4d8983ba067a6c2c1db2515360618e831b14b535d638f90ce9ae7481415c88470fb61fa26b8c633058d35be1d191f89acb18fc2214d63832e357e01f9149040513062608ab2908b07c4422919310e935762ac90f49a97451c6a54d5988a2196a6a9c11d058d353e020836f0fbe1ebc08e82c721e247026a6d36f0405352e01f81429a9309441014d4784be46f26a0d10d0e99339e0218ce69a7b155c89f4d3983ea14ec9ed4d37897e313a699c77d10a1159e14885669a6318c432d473d80b21cf2696c03b1069349e2b18059048e085a692c1e90e4e0d4c42a92049a470e8c1b74d1d8ed205f268cc4f909f634648f58d949a2b011c12f8d1380ce025a688c54122c1343e128874e9a17473c3514cfba68a344267ac4f909f622323f1d1730fc533c62ab9206989b14b42214b87989a0acc5c34ceb98620acc5bf40df89ea13dc27340db81b6037c3984cd390f21a8a668d1ef0cb9083e1888313059a088c29b41d1841e074452984d914ad074626184cd14b907060e881c10aae4db489f8116998332541a94cbf90d6185264ad2170fad323e008851b22212ae6095844295630d948bf49e18b860f2a446c0690735207e27080c503b21c5c15d924b25611bde24183a70d45130655c84c1156119ee38d86c324f519ce94992a68c6f18dc36282c88bdf07e4134449b80e648ba107c9d913c2276a06ec7290d79018612c93c280bb334c0308c95197e037402e8631088a012400992030f12205c214849507a20f7c73a405d805e037464a854b197e111466881f10c620d74422887b0f121e443c788170eca217c214842722aa197432d84ef02ae06540c981970e2a1b0c33a86dd111a224441487cf0906126c050873f00ba06da0adc05f042d04862b88cc081bb013c02480dc80c30124027806101bb047c7024061997e32540308631088a0124027802f002203746fa8e0303e2152c050928d0a4a16c41ae88170f0e1cc4213847f0712207a06ecc95197e012406e812119a6323c669854b0092037409085b10c621114017835d10421e14213815b07124f1c422415b8022149423f839f009239ba090c1f103ea38842e28e1081bb012406e81f11c3503762a185b10c620d7406e8787005e01842928631088a0124008835d102e109c23f839f02b60484398415b8142) (ReplayFast.packedGroup 6 0x3940b18074aa7354b452f55098a365422a9bc01f00360044110910700e954d61358271065653daa99cbc917364cbe38d85db265d2d361598b4caa6354b4a95871d0b0e27e433b87b9253d27e615989f8aa5f0acc5be550389ba138467554dbaa06536c64e8a92a9b73274a6d8ba4aa0729145308a152a062772a96c2b3140d54ae15989fcaa53076c0f089dd05662732a93c2b316c1549652c82b3140554867c88e1b074e3e7aa8aca31064a3022a31c32517dd20be20595210192032c05f85f70bf21c3c38687090c46044c086827104d6518c18b81f904124c7419594f700de074c4179333174628c464e8c08905f06042f2882eaa0b42d486e83a71d0520be99995050e3620bc0f091970fb21deca8a84e1033d5456a8a8aba905f4ccc5098a4b14b628ec33b882e973f055c0aa8b9e85a337f4168531da90e4c72a91c5631f91548631185f5051a09ac138832b29ee547e00d8282aa3b1eac3c582031997332c75954f38c8253caa8dc1fb0519544e303950b2a2553fea7f8c06aa332a941598a8097f72fd41598b6696d32fec1598b68aa2f1724146551595562a1455194751521544e2ba826aaa232dbc1598c0caa1f153ca54550d95120acc5675507aa0e2b22a85c70f0e0a1c3437e8ea72952542628e8606aa0f0acc5424bdf8312061c5ef5505987e302c5e18b8d28ea3072a81c677294553de38787050e1a1bf4a7b50c1a666314285ec5c7079d429e85390eb07464302851d0bd074a428aa80cc5105662e2aa7fc2b316d553f61598c3aa9f702b405581d2a9f3013c233837aa92f004400980f4a6a701b41ce4eef8cea0dfc7778482905f203ca4b81a926a620baa7bd1bb046153d62e3915c90230dfc4089344a9e7521423c546b95a62a54565815528d5536618f94d8a9e31c5426a8500a9df0c94a76c4d721dd53ae19293eea9d30c9437b54e7864a47aaa72d10126b5538e9b1883aa427136490991948e8b1d1443954e1905a1f62921c13f09ba490a93dc31f24f5537e2c39408a9bb01940b454dba96a2ecaa6cc71503ae04fc32a8d5aa9af07740c39431113e0ce29edc5fb27b5342ea2a86751a1553563848dfd22e2059c70194850925534e40987d8a9a315cc9d354cd86fe533428154cf8ad616a2a66d2dd24b9532e00f839ca99307e41334437886e1932a63c24b1c51528e0ed919718c2528aa62c5270a5a181a37bc1570cea0784390919724c61f5441488790ded52c627991490d9252c28f5c13f03c2137c8cb87d50fb21db43bd91ea9ab7055433b8d5aa9871f64a60c187279952fe9b187d0a97b0c441878163045952ee217848ea39b05548e654b9866252de3359342a96b04fc1b48f30a96707e40fe830ea3d747ac0bc54b19066213aa57c56b0b4d52b626f94aba67a061c97154a98ad61692a53c0350e6e1462a52c66b0d7136663008d98a8b3077ca2c54a38e2a195434f54a189a604fca4fd1e523f747ec0bb549d9e623ccc1d28e04a9370cc43319342a9333d0c3088f40a92f05749a25495a10241941f28ed8a9270cac10d948aa9231c14384842f0cca1932a47c587287d5236025814ca49f50c441e88610e46176c26a924f0d361b82a45c2cd061d5226247848b02ca0e72a43c36506c2122aa42c1fd06ca192c29b5483859a0c428fec58928fd47360f1813f23fa4732a40d07f049a3dfa9e1c54704054d360fd81f924c91b969e1824d046a3f42352cf43269a3a82350c6a50dca1a82a3fc6750d45444e8898255264951f61bf908e89ff1c6427f547b8caa1b6a27fc4d509fd5126a2491e4a8f30f9c770543d892250f42455477a2924aa69549154a8eb0384407c15d101d48f691e819ca8e7055c93152bba5764d6aa38c32526dd203e1bf867f101d204640883f4a8df093411a8e2ca8db055ca35c71924dd51a60aa93fca8cf0cac0015465823e357aa31d3a7242e09aaa11c861284551861258f9ea8bf1eac3c5545d84b208fc1258f56a8471c5432a9422a8b704fc0bf539186624e42a2cc0832885356e6ad869ea8af1b1496354558e3e140aa29c023003a03d2a28c1670629513e1ef8e86a89b057424051d5a3aa1402579c15502ae2bcaa25c21b04d151268b28d88a4f7161c93d47478e8e056aa23c1b90969203e40783f4a88b0c9418d8bc4a887055ca199163a2c605f2a20c1e3249d50fe18e929e90cb1c74432543d82c21102a1dcf311e660e8c7a05439843650de1958268a867055ca194e679f16092c7334e9d82aa3a72a1ac71f0f7d50ce1bf867509051efe0f187bea8631c8c281542f8e4613fa777c1b307e922d677788b4a85b161c927542b80b64be43295429825a0ba2a13d12d02d1509633b831f0d45493e391924f0a05508e26d86e0a8433a143088e86a59b4b340bc4edd8e36498a76bc72724dd3b5609881d29203240476e8ed507ae3b5aa0fc7ab0f1608026f7ce911cf20f7c6f7541da83639ec1ec8df0a8370f5c73a43938ad20e4aa0cce87198e438aa0bd3270405505601a8519074e016c39b4cad995a194a89bc17d226e1a7aa09c76f02f950460b383128feb202c3fa540f8086080a052c0a50f11503600e8092a71b4e343c65327a64e1e229f0c00727c1442e885810282b715a40ad4f07a1a23c1c1ec90a8a817076c8cb5409a1c63bec1f2909ca7af4f5c08b54078cd24d0a0d2c8330fa5))) (q (ReplayFast.packedGroup 6 0x20ba95dcf1100763a82417c82f064a07541a392bb105d4c8e01d93c2a577023c2fc8e0300ee51c49fe814f02aa055c9128bb8a52b41b483f83a320c920be0ea808f29ee0d1c4178317149b188c134482f822a044403b828d28d647640a781d702fa1db43ea9333232e31521a3d295105e0d1c2e985e52a4a54e40f4871f257627745118a4d14c14aeea16952aa52b0d1c2039289aa122d462df85e2905f0d1c2df882f080e54242f1482f96a220bc0ea83472a1e023c03b928904d253dc192870928e2314ca94919727fa1f445f081b3035a06d4a2b528996a207544178077062e0caca34950296a320bc5678c51068e1c9c0f185d317ca315c526c4d9257520be4178325068e29342df80030bc529360ea882f065601dc18b93fd034e05545a6858716a120be0ea808f068e5404a8681e92a1e01dc4178a4d2a9e0afca80943110761f141598b93267a2d82526c317149920be391950f0b7e053ca18926f107e0c5c3b6826902ee20bc18381390bc61554174524f8e1e1c340968ed4868f55441a38407249e0c5c944524fa49e55441a3840703d6075403b828d23b2053c94a93fd13ba28145118a3d2a52530c99a5295aa72543462b8be5183e2e3c0eb8187232e31b627980e118d93b6e76d908aa3b31c3c386954713f2476276dcedb07ca41a2944c28d0b925552927c34703d655440ea80770e1e1c3414685c92a8e27e407181d3029e101ca8595092aaa4db418b924ea33346643e8524fa49e54e4a6f952aa49f4ff4a8681d702fa1db43ea90578e4a0d3a4fcc0b72a8d0d1eaa881d5051a551c07180b7252a27e482b93a70e1e1c342f2811503a6059c1a3505783aa55444fc9295051a551c05b80e320ae01dc387870d022a074c0a793fc93f327e494a85e5064a54940f4924e93f34a54aa8828d2a8e02dc07181d500ee1c3c386811503a6053c99189f906564fc24fcc71d27fa5494a9589f903d2161c944532383aa52a41328002a52b554414682732a0254340f4929528822f9462b834926455556a8586070aea09a2a20d5012aa20a341399295062e07a4a869547016e038c013951b03aa5404391953900ee1c3c3868115081a140c0e9883f029e1db4a5081772a5e04e4a208269105e0c1c174866d0cca3662a20c5e50afe5514a2082e9057e535c2ed8be897fb2ff469b5553808600fc798555182220752aa7c709062253dc134551383fa04c487f53358e420d3a69bd2e118a92ff69708d368f7f04ac0a641d583aa18842df87bf080e544a3dfc1d5266a1884a87931b0b7e1c24a89827104d60ff41048491062e1efc5fe5335851607525fec5e30aae22d4a7f951927de303a3dfc3170bc6155c45a94ff2a561c8c0f49431065620fc5a687bb0f7e4cd45fe554b85662de2a99c573074154c61598b8ca9c7538c25c551d8bb6460aa81cbc715264fbc5df4b5185662d44a818a8909ae5402a81c2b316a243bc5c54b518566334c33b89f916a253bc53e4cd38e42334aa7ec2b303c2076c4e654e3896e10d427554db81ca01d2a53c0350f2d4fc6840861120fd4f962b08060a7c7016c39cc0350e714e9ea22953921830c7450a4fc98e424f9239bc0350e6e07fa6fece751d0e36ee1eb8e62998f41cc840886587ae4192417c06f29ed1bde02d80591f91075641780f704661c3c38686fd03aa032408681130dee101c908950b2a1242f4a89953504d609c489f85250b92014c00e806f04124e9c110831703a60b8416a819109c622d443294db18192196a109389198e526401a81f103fe37f43c446f783aa0324065882f081a0ff437b870909224c740b28523295254d237bc82f03aa10341fc83fd01ee1bdc4324cc7a842529c9c44bbb8cea19dc5dd4a4d85664fbc5c94865949a0cac11985e5050a0b8416a8dbb2a6a09ac029820921825084a4c93892a62331c0b894a710c943068609057266632745df5057aa4a4c149f14cc7a84252649c4953100fe4d640f88789198e37f68638fe520ae0d6c054811d0e6136ee2f2857f23fe36eca8c93f110ca075ca954dbbaaa24304999954f2a492936138800329511bde41781d5081a0ff406480cb017e1794384831704e2099c8ff8e3503f20d0437b8dbb181a0d1e1a38a4c9b7754ac18d8b4c8def068437b8347149a5114a9c46f7a9fa1bdca86953903ba0c6ca9946f7864a0c744fc43419bfa4c7a0eac82f01ee1c3c2f28709215a4c6c146954b1b7609cc20383fd07f20754aa38491003654d4aa186f7062e099ca7b8311057e0d04a719519261a176ca7e94d717a9538e1a081a129fa538ca8694d72a4d538e192924f8566493c504434186922934a80950d17ca315c28181870d8a227c1a04a4d86920c94a928a4d14c2288c27685030cea538a37bc28d2a8e006ca9a94a90a725514aa1857f04661794001832b05c243cca8e88650dee11f4aa993332a06541aaa9d09b1d064b261d290b48def12ec37b4865a7e22d344329295a6665402432c71d0cee4a7c432887f252a53f237bd2c90dee55460d0933329fb0acc2ed8b8c8def430415e90ef0dee53f2964d52527c654e496489f8998f1844663554f98761bde37b8c52aa9b13ac273845f0971552ea8b9512aa933f8c1488fceaa8f17241415541aa824442aa2c5512951550e2a994a8aa83004c91d553fa4221032a9ec57307314c6e0dd931aaa77) (q (ReplayFast.packedGroup 6 0x151c29d8f9eab0b3c440b98f7eab073cc40b99064a49f07f4927514b808211648a5549f8c96527aac0c75303fd37fe01f8dfeaaff15148c25529864a54a280cd00f20320e94723557da02a40241d1902c992b1c9464a9222a5bb4b7494e557b830e321a5e6c1db28d52a560c481871799273e4e78a94868f1c841a38352aaf319d466949cf864a273aabbc5870c3555d63848573291254f2ab9c1e903c228c26c0cd812a5255c61928a12aadf1c3c38681a2aadb07840ed89d297332e6418d8a22aad71c941a955699d8e40241ec901aaacf04743cb407f80fe05f230cc7250c315596815900907aa406a0bbc1e102ed558e5df831b14b14a5e94b87e8aac33ffc816869b2061557e094814c9b3704fc6cd48c1864a0c74460555d83d21c9c28188552435556e4359220aab31efc326420f865652cc107555785b60142aaac27b01920a32aa8c1e903c2076c4ed4135826a11e2457c4c9115d553e3628187247b48f436e4a95952a0c6c4ef554d83c2076c4ef55398542099aa9ac8071079227e852889f250154ae97884e6aa5336045e04b9b944a0c6c5cd54e3831a538aa92ca632a1b0c6c5e451cf886613aa6bac71f239e35d2a81c3a51dc153f62e383f907954c8615d94fca45352844a946a183ce1a8275fc4d90e324c82630c89f067521c64388efe915f1c6c8a4922926b51a8606284d724290d1e63086a083ab22bc0ea8ebf0bea188c3108347051a4564141545780be0862885c0c522154dfe9f3828ca4d7078493548af83aa24cca2b937f03aa293c75f82bb115e53f2913c4df244d22be19581df115e1c2419282b1150e2d7ca738b7b232e1f443e2933d2a060afc09c950caa1f1f2c270877b030e4d5aa86d171062229340a784f125dd515e0ea893326fe4eac0ea81e1149e1c84195945712a625fc4c98325232e4bd4a86545783aa293ca50832503aa0cac5278ebf0e12515aa86c1870d8a1794384933d25020afc1499171062229340a784f10cea453aa81c709065652cc99e9281057e09cc18782e9051a088c33686650b7e14daa2bd0fb0d8a0784390919728ae1f543e887d304e61db43e28861051a4cf42e982bf0db20c44327814f05d204e40bc55018bb64d6aa72d4e52501515e159919721f646644a4537f83aa24cc0f08a4f131649ae33b831f19a615fc0aa831f24d5262ea2b898aa1ef43dc49f5095a12a270243fc15501364a7c104887f26fe09aa935cc9d24d64ff2a6ac2bb29a953f61588b90a9ab0ac45bd4ebf83aa3afca6a54df93620acc4bb54d5905e3174a9a545583ce5152a61c1e90a0552fe138826900ce4f2aa54c8610dad515e15d9456a49f493c016510ba2161402685c71f1a1552861598948a93f04d4220546b8cee0c74669537f8ede4dfaa20c18709c24d5a1c9c05f07251d1e14887469d7f188c0ea8ebf149e0c9449953cb808a024a75fcebf0ad6188c00185a4931751044c5498d931a0c949e5498d92860c6c4c65467905e0e72a2bc2b116a55106159896e872f0e5c03a53ab93060acc4e353a7874a42ea8ecc29110893afe3118ebe90230aec4084ebf9d7e075418b857f065624cc15881df03aa293c15d8a2116a53afe2bf81d5149e0c5c1958ebf0566262ca948a209d7f25fc4b794fd14412afe55f899e9707187ca874a4d949a47644bc49bf970626fa526c2b114992e0e15d8ebe949b0aec5c149bf949a26fa8ecc2b3137143de1588a02a12b0ac45c54ebf85622e2255fc2b312e5293e52790f705622e3a527d0f7138924ce52782bb056624ca527c94105622812526c2b312f9288633b8cd2943b04ac2394025802e00940664a019d760a4475f49f99dd20e9c77d49d596d60ac44ce482f80224eaa408c2b116d90d1ea9a828d0036551a0eac347081607541a3882f149a293c2fc85e513f2053c0b389d51462280c51d8a4b01c219d440849d593f2053c2fc84ed0e3e07a4281883b13aa27f44e98a2901c21d0c0c38a1a93ab07a438f85031076202c3e2916b107e20a44fc81670c4617e42f294371442082413989d51dde2804070829c93ab29044ea92811439293e52681d5068e20bc2fc85e514b628d44ef8a07147e4e9c0f480e10692135c74b837f149e059c4fc4a4d949a0c9455f4d378746194a55fc1d5068e20bc3108111157e4db4195949493f30454087870f0e1a074c4fc8a20957f519c4174a4d83aa0d1c4178a4d011e17e470185f50bee04443108d3726da510455f8c09183630f41bf90b91dd20f948474abf83aa0d1c2fc85f70bea510418b85e503c62afc08a86230e1252cc03b9437144209cc8ec9547029e0c1c013909523a12afe5578a89157e0d24a668aa6a12b078ca5090950e4e140a84ac83f10761db43e2817702720ba43328c3325022f6a69bc1d5022a0d1c3118621022220bc5268317011e17e470180770e0a2884134913123b227e40a7815f02ce0c1ca2b90951812306c61e8d372a9a0dfc85a545783c60c5c84a85592a9a0ba425b813917fa527a84ac51f0ab619b48da84eb09722ff484a544186565352526c6210bf2519c9b68a2122620cac663482f868e20bc18b81d5011e53dc52649cf863a273aa16c31d14154fc60ed8cd294430444310828c905f0d1c41793a70bf2179499989db142628ec39081db0cee13cc52e9335297e28829d3ca5b29da277a417c3470c42) (ReplayFast.packedGroup 6 0x1b6ab4cc2630b595a5e36d927726695a562c38dc8ad2749dc1a85691818a321ab47d67f0a6e0f0c25b481da6b200fc08e881c8de7163437954a3863a528ab46c56f27414b2e26f92cb244d5a2e2a8866ead1315641b9567786c61554b3b4c9f993e2fe20c6c18d00595a1eb3c8dc2ad0b35f422684531b6e12746e15139863e44e293cd279069d5a0e956834ead03071425c567f8d961b3429b46f3810e1bcab3ec04f06f51bce19386f2a30f15248c3513b81720f42379c6f3035606d4374913aacf715b4344853699e701346795663acc636dab3cc45719c159de2e18536acc7108c41096631a1116f627984ef015216f41e05675851e4edab39c72b2c5d59c62298dc2a37f118c8df5187889a0dbc8c3842389de13c43188422acdf02c401653a589e613c49d2566da30e1092b35c44506e9109627784f1023e1092b34c069012d0b1e31c82c6814f153405356678062022ab32c3f72b21598e3c985188e471c8c280566186861a1c38852598bbe496265bc0bb196d597e20480e7226a56460399590acbb16742cb8536a1f343e4118565b9dc23ba41d18efaab2315ec1ce46e58dca5642962c68d09211b26292851d0b55062e364818b22924b1419f5659830e4a049679356a6e7152c9b9565794d602044e952e3830e4b8c94053bfa77e44d2b2ac0ef045d594e00d80eb045e44d2b28d1312c920f3ab27c6470c861c42b26c6890e22191c249564b8aae4442b24c0eb224d591e22f9232ac8b338c2b7935300e644d2b21c571045d5906362928122021b6ab1fc63d0c761c42b1ec26123a535ae97a833a8537038414d4d679ad6359c0e9563b8a9e1692b1cc6830d0214dab1bc35303661f543b692e8ac6b17b48d85633866209c299fc1e5267d58c683c9083089a4192b17c6850d6958b60f28081056e4cfe99f8108ac570aecab5562982ae19d439083530faa1db441488791b664cc4228869ea5d3077c974520fa41e55aab13c6f10c351fa619287e8ac4b121c038839eac471a142485621855a321ab0fc5250a5a110400e839cabcb390481683a92011537eb0c8ae5056225a27dcd4d529bd3d2eaf28fb904a209147a555ffabfe2c42a9ec3992a7a58762bb8710ac37582c2d653a78ae2099a55fd0a1274e3a22408c811157d586615d82b312ad585e24d82ab0c0a54f2b0ac72b0a15584e9af802d23d2019c155561192d60aec5a24fc3846a09247e14095802e007c04a4d658a360dea23ac47d1aca11d2b07c1e506a155de38e9576ac1b1c24189560b84ce15c42d256098a4e1692a65c52b2995581e0f28103243e0d3ab02c52726a53ca6794900b206e116479155e5a00657947b0560380d20252b00d00b0752390aaffcb2f0b0e2cb2afed00b204a113c79155fb809e0dd2afcc5cb079538f672183db1c7957de38286f90c594a5e37c87030d69491e0f492968e671c94923834c828f1534227811f26f5050607f8733011100160a38005028157d62b785a8a77b4ef40ff55f380b6184429d82590ac20e9c3d455f1835e0fcaaf7ca65056629daaf6d0e5074e42eaaf5c5570bc557a6190831914255656ace9594abcf11643d955c185662b9a7eac5c91fa956d62a695b4aaff174cabf54bb8d1252eaa41c68b2905524e34594929d3b0c7c74e525d8be24972a08c69128214fb62bd93eca483171c92047b783ee1eda674c54f19d11cee0aa873a9f733ee411b8f6ca807570419195e68aeb15d4a0155e786322e9aaccc3fd1c05187e30f9598abcb08ec7d855e386420c8c52355e1a00a3fdc1f28ec0abbf3f1411b8f86abbb426c77c83d9218947ee0f191faabb7005400e8096abb315ac2a985a88f3f12840c8425d84ba1e7c3ea55d78b8e0f2aa97d52f185d575605b81310321574e00b801f012d56467b4902d04763ed25b6d59105720ab45b655d18aae4db2ad9c0672b65573e0e184b4ab9b02e425581909e53573479484531e39573622b84552021572e15682b916f557261918a5a960b06240c38b04ab8f039c08b55c5a0fe09047e055c38aea08aaacec2ad05722e227a6cf4d2b39570658c831d15d956fe58c832513d149264f982b313c52b5656a82b315ed186630c956a9fab15d49244e2f9c8e094c7b74e159c2a3f547d482391d21385670a8e21047638ba70ac2531c2956f62b983fd0c0d56ee30c9220ab73400c7fb83a91c7156de043817ca8df16342c58c2ea8bb16342c58a5e8c3321ac30c53eb8a961cf27acc70f0e1a4c4c8da4d41852235027a6d45d28de4faa716cadd05662cb2399c73303fd1ece63f854d00861eca712c24b0e6d38567ac82471f51383e7a68e251c3e383c1228e149c4b389412882371c5938967128e5c9e9b3d347abc25b0486093c7ab4f4dab6e3d341238f82ab6f094c11c8fc2ab6b151429f8fa8a15315042a3854d215156ce2ba822cab630f5c7b34e25847638926a0c2471a81393631886331c9956be319865cab5b4024ad5d03108b23c82ad4ce4504a2384aad3c6310cb956967208fb52b4708e47b455a1a02a40241d28e40ab3f405472083a720595676720902d048e3ed2acdc4d728930774a24559385aa564aaccc56b2b2f153c2d45595967e0acc5715593862a0ccaac8cad905662c5aac7ce411ed2094c816558d9cb63dfc11c8fc0ab170ccc16a9450ab133f0483f82471cb5283e18e8a0eab0f))))) (q (q (q (ReplayFast.packedGroup 6 0x416c06083e71906414466dc45f20a9320e1af80c106e2148c641802d00a61114657cf770717047c1ae803903e2333466d838b0f11320e0608559088a0f7c1f38c83209604641e884951eee416c6668789102e5ab48284c8388be10d41e8904c8183030462fc01506e9030666f8c8318be01dc09c85d3017e46341b9968906ea03048284c8399060f7c1f38cae9a0f0f9c82a4cdf99060f7c1f38caf20a21144b44905a995f412c4ef90549907147c1b94c6987de0e3a62fd2b91c9d289631f89df893a1102439d21f02091d7e0ec80c50ebd1f9618d82b30c311efe009804524751e0e18d92aa8d2f094ca0a464185720aec4b645b9a1ba184486f42d787aa0f6c84f41959b1621ca006c1c7032a35549cc8707001a12d46e081bf0e02142c6da8159039a073c38582dd05b60b546838dd319be359c35c854b007e112408f82371a9a4dec6af84cd09b20c94623400d832a35549cc8db502b207340e781bf038e00346e9863105b60b546838cdf1ace152c01f8451023e08dc101937b0f1e217c9c3400d832a35540068d7b0686190416980152dd106566838159037e071c0e681cf032a0b846b3823705da0b9c6e9854b001a35ec02782010f121ebc6b881231b6a085623387be832b06546578cdf1a0e00fc0068d7b02b20b5c0248c8300b208e410a8159050e34a4b598d4285af00346bd964b032a08566e68783051906566838cdf007e00346bd8159050a0134694828b1a86373411a8291278616dc3c48007221a21d413b815b1b4202748948d90801b341c0068dcd0086065416b8d5505ce337c08e82871a5205640e681cf037e071c6a182350522085417682e31acd065668389df05ae35546e980430a9a00346e68159039a073c0df81c7050e34a48b787890f5e065422c8cdf05c2359c17682371ae2350c00596b2832b00346e6854d1ba60b5c6aa8043050e34a48b787910fca1e3c42f87650f12027c319835702b207cc62f937307b219746d087150b8631d46e393b50ac61d64442869705c21e1c66f85b90b7604743b18143109a065439d941293bf00346e6828b195d0b5e9cc8db505ba374c318844d008600346e687010e16277c6cb82d70a4e1ae49b983b92769277e9cc8db505ba374c318844d008607340e781bf038e337c16a8d6710f60c949b9489b8522349a006c89b017e0d9c006800891370f946574783850a32bc1a293e707be3682006c00d05ce374a006c3451136341c021878308b2337c2268db5273235542a281590b6e45bc3c480070f5e277c6b8800d18d209da4efc159039a073c0df81c705da0b846b34783868a1e0c44dcd2927ce0f5c6d047838a8a05640e6870b144a277c24783e507ae32bc6d0804b0162033407b81111906350c02c823f113635041d28dc70f063642512c3e506ce00224efc12b07ca0f5c1f08caf1b42370424e8463274614b4220488f88da1d2219cd2f5067113e627c92a085df149c28f85aa8353298c1778a5b111e277c26c90a5107a1dd48e381a8911f277c53182ef14b6223c07396f3224d285e204913085df4cac53196f1265628942e991011286298c44784050e36079415b8a3f13ea13cc06b96f5054e086c50b828d017e277cb7581871b0a1dcc3ba87c50e861f4c99e82ef069d5bde32282d2adeb09cc53189df2dd65962995d10112860794531871b13be471cb75932aa203102c52f888f01ce449c1398a2514c6277cb75928122025b8a447ca630bf6297c2f285db111e27d415c954d2b75223e4ef954d0bf6297c27085db111e28928cac51f0bc5223e3028a3f0bf6297c39284f30bca4d6c443888f11261f149b188670fb64cf430a905705e215fc18b944b142d19e63e284d90d8a061c940936326b622748ca86790cfa1e9ab79c273113e2892b78c5db14bd5bbe0e5848caddb11f479a8478a70718c408f9382add7298c27089deadd311ac93f4b8384c62e0c15541a99b0a2892085d44514bd041608281a90215589e38e87d50fae21e443396270d455b9e0aa877e990f1c6c0c484cd190d44761eb911ca5ef488c0c392f6adcb090c12386a2adc71c5ca8056e181ce499489381d30c064fea0d1c0f32c9e068ab6fc6870d794c66105931882f705ec95bc1e1256d0b1e09182c684db048c13682c6adbb150410056db8b860f42b14c1e12c515b662cd85a10a6d509ea1381d289271c0c24956d78a56148c2d256d5ad9a546a3a9c03b22de1d4c06356d38a7e152487256d1a0ca41e42278f2cad9f0c8452f56b1ad62423ab66c5310a46178ab65c52f0a42178ab64c51b073d5b1e292851d0b495b1675493ed28215b0e1a2872d0bf61c42b60c5a30e520cbc35e4ed58686057c76a96bf8d0e0c42b5ec2cb061946962a991a48e6b474431642178e6a085ab5dc3f725095ae61fb83cead6f3d0c84f844f21b151d62f8947483eb07d404f8730ad6b03fcaf956b385221e6a6a6c54b1a9a569ab58d0bb089a42c2b57c11f08a25ab63188428ad57155c9ca55a3809a03323cdc09f0a19144e11f95a28a1b144c287850d0f3609da289c203014a1e24289800704ed5aa62a082530a324a6465d40a5814a080ab53d3ed01e65642b52c4d903ba45b2b51c68509155a8633386610a6d5a7e1a286030e2148560ee9214ad3b0b748b8569b8ade0e620c7c46b2d1106360c7818cacdf0114b3752d1a5a2) (q (ReplayFast.packedGroup 6 0x1b140a94eb98c0a3ae275ec0210a523d2c35e8687045d3ae61b0836301e6100a6b5c685290d355686a909b089a438267ac369213532961d390908f3b03cc3ce4a978a36149c2cb87348673434c75c408d86722a5c0464be7a5022b4697a940a952f597c04c43af895a064219cc09919ea023494291f325aa46b42b793a10b5a0cb48b882bf04e615fc03b837d080e0ebc15c95510672554452c8c5317c22b241908ca486732a5c5f38a6115a2061c19c920c952f35544ee8a97241a1b146b54d558e321364280883b108e1f143ed9281241a288a1d7d551075e2cfc53b8b47261e13643e5884324090ebe1d78d9114d6535c57e43af962a2c1c5a18a7525020ebc3e44cf5811a0d1467a806906c2026404b93d12bb6574c07380492c2e380cac8857b0aea440c8f984071b5a059c75e832d050e0b8c397855b0e2259fc0c88d549d7b023404c80e72c2e01a4701910302ce56448f98097009245c413e8f73050e4f5275bc01500260642701d2d51c060aaa74bd52b09d5371e33486ba811b023404c4d2d87ee335a572d64f08812b561588ad88c270ac4571408d95aa02349f68613111a34b4a0888832665184e2048ad5011a184c924947115c936b62bb869127412b5604693ed00ee0df43098dad111a34b4a0888831b8e102c9248ae528d22b526e3c883168227c4a348af49b5b101c5a089f1064a07846e38b331a5a4ff4a08815515e934b619986912b15184e3098da695cb57045a24613811a01a42b786c923ae184a1d6d25509cd023604683ad2bea153c28e80690c271efc04b421987ca0f646d6415389b207748c1408d82a602346d3860f075a04440348cf500ee086404b9309008e184c1468ae529a6178c90084072b6a5652309c069012e011c984861315cb00241ec8d7a84330eb403b92490e56565438983172b4e49ba0a9cda702a502366d3808d02a7183c1d693ed00ee49240a9888d28222b5410c959507e31cac35e41539b4e0eb49248069012e4fb403b84072b2a054ca088ad50433055418d8ed682a701a41cf851b0a4a178c3df408d82a602340a981111dd9054e03483f7073a149474b408d9b4e431c1f88317075a4fb4034807726122b94309872b249256547e58ed70ac605540a98f93043202346964ae59af60a1c1f28dac8c274f4430780692b3233d494887108c1f15dc34293a087e30eb49f6837d062e49241f88fcb05223f821f8cae50c1e184c0f090570fb2210c409850307e22b8c2038ada9d573ddc9ff95c49d2f4f441e74da7a7da1b923fbc49f0d9d09061208f5107b21fdc11a8eb68fef3af41268eaa875b102420583ac8feb0f8c1ec8da6875b1ca4942888d075a19acb1743ada50a4fb403b837d0dca1fd456c8ae315d22b741d6927509fd1fd63fb8b15163e2cac92e87f507591fde39381e90fee133e26a84cf16611fde74b8501161e2c7441f87f7075b0da41d655b5a4920c5c76b95a782aa0cb456a553391e20acc46e54d38b7e17043884e9781c217c474b52ab85724aaaa28c2b7138d50c678185370b8a449a972d2e513e5505655a8c2927de30c2a09cb3f165a27cc6cd8a76a76b16fc2e2921ca73319a42ad538785420a32988d2d5217a4c42140c2810bfe4872995c95305622a1a988d131054d4b9615b8940a55724c415d89f2a54310c40b08d96a15318fc2204f8da15256d47c6853b1f154a1e7cf869b1f45487e97290e2a38f3dfc6e99064938b584415c82b71389458e4d882b7165944a696a913081d70d1407580b903a544062188478a0ab3d0c22c90e6a0a73bd42268efe874315dc34283a0a09f534ca05504d855a2e3a7e6c2ad056e25da7e3c4eb09ce127423c4f97a62213aa7a7d4e309cd09067cb8f4f04823e2a7cbc24d046a3f1a7a8cf51049a08d47e64f519f2e09047a84d1b8a92346a6b8c52d1ae13ade1208eb6a0930ae415682b712fd411e07480e3079d3f0e7e082911fb93efe31982c89ee70d840fc857b1ee6440a7bbc24d1f853dd62fd81d49ee7520c29b4dd38a9a339a6e6c25704923e7a6e3c15722c64d226e0c5f92a6536d639586850d79368607382aa8ec30dd43b083729b2f1a142474d91a50e50c26c5c69128a135c613e88969acf52ac2ee4a2588c228926aac1d3022a02626a1c0312d6935062e584a307a134a62ce96389a0f32dc8f983cc816b02d41fd83cc99b7149c28f85a4995f128cafc4c83845e218c035912688db011c0338263012d03061f2904307ce030479595fb08da415263bc46d2bf50e2e63b83f72222004400993d9073903061ef8c8300260304888904b18ee4112060cf77195e0304683845f06b2320c009844503e233343c4878f102e217c6948d41023e18c41c58cdb0712109a6a0c7eb20a534a61ac856120a2336e2a1863119da569a657c0c11a0e11ac82d4c8381820f9c66d9051195e320c02d80c1088a0f9c82a8f7708d60e2c82d4c83a08a320c1f383df0182350c6578d291a81350e28e85251a864444008839d07ee412a6a1d04708d641226a0c51d0a4a44447ba801119bf0fdc1ce4caf990614746574c8399060304683845f20a1320e1f38c8320a932be9b68e4e8ecf1d9cb564c83818211142358c832222017465783df19be34a482796b9209134a6060844507be0e2c02c8fbf209659948224cdf9eea5ae47b94caf80b632bc82d4c838ab2) (ReplayFast.packedGroup 6 0x423c1aa8817084e0e1c39888d5815202847ef82891dc10efe1b2835f2132108409186391f0e07c41b1909306c2423c1dc835511aa554c8b78789102e31bc2138385070e0efc3c348d586be229417390a0914b0d941af90990842048c7c3836321260d8484783b9055e0d542a588a51e62235483288d904020944aef846d213923661b2835f213218e415787890f1e1ebc42f82c70eb20bb484e846d1f8923561af836321260d8484782af00420d5400c8d1501263f1402f88b302223b82459c1f1116510861af835507720d84847836321260d9484c8f8720860b7485088a5084122ce01d80a1251d2296318854b03e200fc666811f0f121e4c40b842708520e141c38785077f0efc39848a383e2151c2da932d22dd1f061c3842a8f370abc1af83630f3604442ec479b855e008400c8092883f4c3420f909307be3b822ecd5dd0f82424c1ee8ee08b2b098c8f343b9855e16541dc879b1d650ee62ca83631f260f641dc459587720d8c1b287b318fe11143c591171146176493a835f06c6107c986854d0a6614bc1728d3518ea5b2c34a87290a5218242ca8233049a3af22ecc3650bb20f6477a844f1d41228e157879b804e006435f45d986c60d94861844f1e6d107e1eb841e8a53431c20ec3d91df50ee61af836321260abc01083b907be45ec77043b986be427cb658925051623544878ee103b6138406286c51166460c205891685af00ec3cd42af86be0d8c1dc909306c2423c2908529055e22d416b862703420f7c77085d90b5635ac451836106be0abc1dc8e63083a092c9ce48a3804e0064476837f11d2102406645d984660ee41af836321260d8415788b505ae189c0d083df1dc2398c847805b06ca42641aa8285273a3f7c0f880350a8e02a410187890e62048c08f904308430b6c79842d78a4214a41b0835f055e22d42d482330772398c847805b06ca42641b1909306aa108445296cb03420b5c2da83df1dc223640ed8285273a3f7c01a85470152080c3c4878d000e1cc48c891a70246047c6b3442186c20d7c157841d05661084b6581a088431484294836106be0abc45a85a904660ee4731836321260f7c2ec8ee1050a4e747ef8035282d0ffe2b480a4855f0ffc45988d5055e02fc48781870842102cacd891688430ee41af891f124a5b2c2ed909e855f23541ff88b311460d7c1dc8e6306c2423c02d836521320d8c849841d06aa3b84856931b00620f7c061848d213e244c47283b5084224443988eb908121d3447c891f055e599a472c36306ca245425c86c1124a5b2c2058153122d0ffe1af83b91cc61074013801901ee03fc0668ee087730ee41ff890e90573e4c1ec8eb28f830f541f18eec87ff0ee446a802700320d8c41587c107fe0332461c719242520ae415823307721074013801906ca0ffc45980cd01fe3acc77a854d19ce113c82982e71d410ffe0c383b9083a0ffc47c82b3123e102c204891712221c9c26b94c30be2038490a883b07b24a921ffc3b91d72244427980e710560ffc90c921d24ca247c9eb87090bca1bf410d8725017e521c4838913081a19fc90884bb1b0a1dcc9b1892487ff03dc11983b906be0d8c143828506724c342a683fe90570ee420e836311ca462415b82b923ce22cc48f92190816245c0f48285262a09543e0ce7507b237aa20fc3e51dd90ee6415836106be10749ce841f077246243e083a51c52475c8868789014d1f0646183b986be0d8445a85210a520d8c1dc82610b52189c0d087c110930e941eb90ae8f830d8ca0d43b986be0d849ce854d083e20ac45a841d0a520d8c1b287c11cfa39d472d824904061e243c787af10be0b1c72788490d2a0ee41eb81a090930d9473e82db05ba46b46988e888f830d7c1b0939d0a9a107c41588b5083a0d8c1b283a5049642bc8368849040638d43c7869510be1f0419481731e660b9c16d96b121764dac822482b85d60d841af88b5083a0084294836306ca24849ce841f0a9a20ac1d2824b215e42c482288c31092080c31c822f1c6a1e3c130869510be41b418d81471e660b9cb58865b217520ae1af8361273a153420f892105d622d4010852906ca39f4727863919f608bc11982610406396c18e831b0f1e051c42f8e0505ce20ac7444cfb86ca39f409183631cea0d8473781f1083a14bc1aa91891c52080c02f87890e62443405480a102b638c46f5828f19fd2486175802b0a660b4a461c36106c642bc1af88b50a4214a442485a91c6a0cc413348498c4e0f5c85c46e7a57a194a289c6872d81107e01b80431c3510767b48e4106be0d84ad085130466402401b901500b60d94811854d11863ffc4248f2112420bac6468913083a40c42268dd2883b0d7c804854d06ca408c6e9820305be107420f87890dce3fba490c907063633ea461c35f2012153472083612b42144c119901500b60d94811831706620cac39c8dd31242241c461844d089e1c840f28d5a8a270084290852911ca3da42898253049e3ed48168fff045e0cb48e95189a31208d4a6343ff86c20d8c1eb8e75215e016c01b808b07fe1e2c1018f92a4eb414c1ec90cb06be0d8c1b29093089a430a937d00907ae406a906c7030df21ae28f0c0c51d8d475e2b49456a35b0d7c1b290d3a3c242847a2844f21b5424610d82669e973aac7a544bf897e51da7bbc303045d3dce05f928a9ea3))) (q (ReplayFast.packedGroup 6 0x1c2437e86b6a36f118c8db522783e24ef290ac4e30a1606ec97852138c7e11948da51fd8ae207e42a886ad228258fc2e68536a3df15c413185a88ae715ccb0e400f801e50c254bc00f152d47a600792d69a53003c6944d71801e35c28f3c00f2db1475e00796a0a3ab003cb3751d1801e5a3a8e0c00f2cfd46b6007967a8e6b003c39a418d801e06328d3c00f2c25466e0079638a317003c92f5177801e59728b1c00f24b1453e007924e841f003c107512f801e54da1a0c00f0681446600795129b33003c6cc4e0d801e3832885c00f23dd44260079340a20f003c8e050ff801e4c7a3cac00f0f293c0e0078f02a19f003c92b5097801e474244bc00f112d41c6007919aa0c3003c8975053801e441a7e4c00f22111b5e00790fe805b003c0164537801e14da361d40b24ee1b7a1dac4c90bd6176c38b86c3076a224436b4d07a262341caeb96489daf055c76b4f538c8e127c2214f09807e4e7a77ac03f1de718cc9b94eed83fa07e419682ae9d9f1624b1347b7823a18cc3db41c9838e072264ec51f1939230e0ee88c2919f07944674ec58e36583a1c0c4c907013afe38d935a870717b41c148ad915a54ca053c043014d3af615c961885a314d41684eb98e4e530a740c13105a539c60f2962a9caf13d4b614e5382be5af2726c00f051e054c8f4487f863e21fa71ac1dd23a9327629394f28e7707dc39d490583ae489a481c3251f910b4634582d091ff1c84a4748fd864a4ff247dc681293523de18d8c9c91eb1c84a1f48dda3e645da467c2b106a523062bf891491432304450890c917f148c29585a8915b0ab40a948a78e36583c8a288a691430c6c18e88ca866f0f6c73242f584863d4a179c33705e60bd48a7489d81ae4cfa3d3c4d923891df622184768e7f162c0f0832112291b86190962c82a7054c161d34d03f207ec57c80252da907be274850a82a707bc39f8153081623f20a9c9050586233c47b86c502a602fc6c2877d0dc1054e467951b0ba6054a39fc2c3119e076c4568025018a241438d88f7247e174ca8d42c3919e13844824211804a546a0f7c905119e393471a88ff11ee395c45f81db232e1f5443c872503fa07e40f788f51b160cb419588fb120647f446e41ef83b6465c3e887c525024cf436281870fa621843ec877b0faa1eec39288a103de0b0416181551ca604f4270819f0dba227404f90cf0f4e1e9433e873f04220be2729c1db232e1f643bd8e529caf076c8cb87d90ef607f417481391ca713848ee4e4d83fa07e418b88bf064a0c6c72689029c6b38d44674e4d855e23d271ac1db11fe2414327872511ee061c36284e125a202fcb6a46e389ae4712370c1dd09b2211c94146df8dc21b8c36f4d6b83ae3afc99e482786fe202c41383f50de24d126b3d12924c9356e2b88263237934c6058924c99ff1884314963e99f723c42ed88f291a7229c466808511a5339e7268e530c723a02263c4c709be134c6244cc183ba135c8854927a092537a492cb2b14de4fbc59849219d8a401c1f2901e923f458c15d82b912c1245e0b98e40922b1c946604913a5564b92488c54f0bc5243e00786610cce4702484c54906dd241e1d3906091f31c9c92348ed9cae0e8c72e48e9874a0ea483848e58c4e22d246cc7290b461ada46ac04326e522963ee9267236121a62bf8d8c90031a1c18947c18cee0c7434f479ba06a447480e47999e123bcc84b83df1dcd1afe3e993348c37399473883a31d15078e0f193468b2b17e43164483874e120a299cf750c590e4629e839110d114be0f194f08a5317c4a664521855a4712236c32327dd0ed640987cf076a57c4915442b864a502a210d4a91079106e23c84e8877f103420b83b981d2100a1c2c37f24b90e0e39282b30c3503060608ece87030ed488c43658d861c6c36d43638d0e4d0a1b0d2f5267907260e4871086bf414c77043558a9a503a157c687061d009e88691d6804300e49c24019a3163f02007c00f055e008400c836101260d54013835f07b23ba21afc111055d009e013800f07b20d52013c2af004200640498111012e0d7c1318233001e009c2978ec71d663aec2a6804300be15a4052828f050628021afc2af00320ee40108093001e0d8c1af83a3022214a21afc00f06c20ee4157835f06c642bc08883d92cb50d5600783b9055e009c00c836106c642bc1d190c70d7e14bc1af836318ea107a015c4f109de10aa007c00f077e111401580190299003e1af8f8703e20d9484c836321260d8484783b906aa554c798811f0702427c2108383001e143c28b916f0f12205c3e08730870714cc3cd83bf088a46b41af8381213e34d46b5836521321484297849508360e0c49385e3080a13921c1c35f06c60ed4849400f83e20e141c1837f001e1cc4410878908d90e160f883c1070a201440083870f26446c236c799085510861af836311aa424a1c2c00f100a0f021c0c3bf235a111429985210cde0ee41af836321260d9484c8f87077e554c8d683551ad60e04451863905ba410a1c0c35f06c2423c1578381070a15a42b089271f8a427475c8594877f0d7c45290a108420afc7c3879b07720abc29983bf0a8e150484f909d11b211bc2368d351f8a0b943539065061e0bb448448d986be07c415780210032554c79888d90f124d64119809691b30d941af9099024618e41b1909306c2) (q (ReplayFast.packedGroup 6 0x33060d78cc0936b116477f49af85ce55624a7c94f135e4fbc4da49f993f237aab24c64d1b8a10bc0b4563fa1f211da775ceeb1dce0e946f94ee59dca37aa21bd1c1086d58e687c962d9b8a46d2b15ca4506362eca83dc45908ae426a797c57307391a3e797908908a241ea345c68f0d1614dab0ed1c1031a12dab0cd3bd0885584e14781530c0617fc8eb92d8ac23172c38851fba3f61fc2a0dd3550d75446688c941aa0ab49641744f83a0aa427a7bdc6a90d5e1c427bccf791f060e8c7bd560f9f3e3e1c1d18f90ac13386c7cf83a91f0d57e62e28536abe7008c0b455f19a720ba2aefcdc508f54d4e9a988b4abbb51140e94489974a303447b8a3280e301c42444cd1816603d25aac6d7221202f2503cb550636281a380c7010e1e18b20a2ccd10289575e7e48e10ab8b38c47f283a91fbd570600681d2ab17562c74355b5a7a64d72ad4d131083d569e34386b69eef15e47bb558b82e63d0aab8c20902b2191418492ab0a6d54f68848116aa6f08240ac81d320a637eaa99c01d234d54ae01995f2a8570e9ca15551382d2074aa7dc0430a9a09341d18caca9e7097c91b54f18a3608c2a6fc79306a9534e19593b68f5301642b187a8a99b27f41928b6ea98f496491554c39b4a08c2a54c0dd0d7615548cd549b825200b2a47c987063a26826a5cd4b26b1521e05c81d2a8f747042585119816e4462a22c12d02d143069cb82e882175114860810a975f0c6c5d75469a0623da477a8feea8af0ab44be544d8a964582a1fc31d174550c67e4848ca84f173c91d541b825a074aa0bc6852911503e1ac835d20254ffe8eb8cb2a7fb44d4aec82aaa7ab0ac456f48cb92e60ab44ae401f803a007c00d8597119512b625681c8a77f09741a953bda38212da9cfc6c905054e0e817901b07b640aa9b5d1c119794d3628a86510b1d4ad673a8d43215d122624492b4a5bb1194b44510fa5ba429242ac15f026d1fa688788550fd14d1e07680e308294d161e186cd2d02100a9a0c627265b153cafa503ba076092c1268e92a63f138c97886fb0a154c56242849f09421c4406f95989a33137c68c531380de01ac0e94d238a7a116469151f98752094c6e951a38a9247e23b1c4590ec6468c484530d816e074a97ac6c52d494b9633585a325b70cc435d503b9ee240ec1298e4886830cac1a052d7879e0f342e584b4a5a30a84aa352cdab0a386a31dc66f259a18ec31e86230c561c42966d6090cdd4af6235918c9773151c10040df81be2ee28fec0df23f915ce06f857299ff037c67f40eb81be03aa955c0df29a52b9606f8ae4a553037ca1352a581be5bda8ddc0df2dc1463e06f969e9dab037c76a515381be59328a0c0df277d44b606f94faa1f3037cb27506181be58fa753c0df2a7937ee06f90f89ba3037cb304dcb81be3a9a674c0df19d1191606f86448f2b037c3ca4dc581be4c4a6d8c0df22a50a8e06f82a29b4b037c8dd4d8781be463a6bcc0df228134ee06f90609a73037c896471181be1c420e9c0df03a5348618b8dfb222656a268cc71528f533e60ed968323b932f606f964f25b532ce8cd86b89957037c5dc839c9947019c131923498f3149c28f85a88ca71e2c88b8652906b004c1e641c18c6234e206fc1c101be3712090c26102410bb617682c68e1b15c42d442c9989a0f4a13ac27505911bfe2a595ae89f7161c2c58a7889ef0e8c6e944f5856656ea0f1c15703c507060e084f509f610320e0c1c109f613dc65983cb1b49070627d84f719660f2c1ed83d50382189c65591ff1b0d07061ea83dd0e1a1bfc3168dcb09ea13ec0e08ca3081e33e469d811118f203dc41a82891a4120d601a88350d2e1e2465e8d18838313d427d81c1081d32f6886889a996732cc292852d0a62458a659c6ff196632ac65e8d791b620f546c34d7987c20f6c6bc4cbd8a3a14c429691ff0e6932ae6558cbd07ba36c2655c3e707b632aa659c4f709f645d46e883e719654a3e34186810e12458c9ae514386ea0dcc0089142a5071354692429981ae17c415882988347181427d8345034537be128824f1bdd49de38486fd0c0217f493ad2590d7149c638c9270a4cf0b8cb4e525f8cfe513292cc6690cc614da92bc2b1056e2b8a927d3ed1d51491e0b99382987b193c17448d387ce403a454c6850d711f760fc826b0d62099a108c5db0c310256216848c804b14c40fc87dd004a02544548f4d18ea08423eec7dd004b007c00b80252a36024c29881f918ea09aa453c11d244d1f7601281532a360ac461e871b114e45e43ec875d0fba03144694e01a5520e0261ec53103f202544798c751e992f062f68914977301c47004bab818a455a52dc0f1005924360d9817c8eb3062424c8195834a502a0a1c54b04a206543ac40018002002c0a14429823e10a246dc52b0a4616aa468c52b0ae215bc03a802c919716743dc417585c205d23dcd1c1032105d602580bf027202b40938175081610242d181810afe532401682670412088410e9551119606643ba883d0fa63ae445d84f30f722f045c58a5b063603840aa92cc8f731ee4ab893349197273c9998acb0f722a4245dcbab28d6306a450cc3d28d62ee23dcc72111ea0c7433b87b882eb168c0e1818100ee099436b826322320c340ba88bb11a2236c0aa88fc82eb22840ed81990eee1dd43b687d3266a24340ba88caa457) (ReplayFast.packedGroup 6 0x13e425490d3148630ac9358bb09c570cc454b4d878d9248ea65ac01f2d612a5ebdb8a97196a102cbd582852432218c6c3918911dd361e65a8a97050a486443197b706665e3cbd586230816043408982e123fe167435885970e5200246c391c109ce11f4bcb90d3165630b455984e11c555ede0888a96996b0ccc394978f269632d254bc3332f6e1674394978f2a362a5c204840b2f72073c3118d87238220e42738d870b3a1ac4a8d872905c20a342e6917721f211dc1b98888af730cccbdb978f1ab64f448ef828d2522551cbc857b786665e3ca8d9428af1f189c19985e10bbe102cbd587292f6e5e3c0fc8f4d11dd5ede39485e10bbe574cbc754f7aa8e006ca7b4009817e1c048ff8008af6b129c27357b38a5a173451d8710af5f13f4bd757b19f92123abd7c4e726165eb686e8f9d216a1a5c74155df831a00b427395dea9b7032c0648fc92d62536c2468133219d5c5e84b9716af570c5c99957a9a18a437c1ef8ef8875b5d7c1d6847caf4f5d7c048847d08f23f1c7cb8b54af4b4bf487757a3a4320a1c8fb518189aa4602bd0c0e324753ede05b82829c5738ac7218fb704723daabcfcdc5219d351e088936d051a146c28e80b71a8e477c1414a4b949611f2bcec4eb093e11e29b7d36f11795e6e86f90c52f330f5c1ef909b23fe3be2bcbcdc515c950a63949428af2b0a1c90c48f989aa135c54588f914f55e4e2e69791801a361a528d291051929065208a3714a22824a3a8a18a3031c648c084fea85350a4316578fa33632d617186b488431c6421047f58fea32d2210c4210a0141c683890c4af1b086c8ef578ba0fe41b40019295074e4db472d5789ab2215bca088398af0f0afc99e572dae5a5042bc2cca328225a32bc1c115021e074a27cc4f90e215e063948a96a8bf0af4a2f81fe91f30ab447c577f81720f32bbed31304595ddebbb8ffeab4b3a0c7ce824b20553d561e7841e9c573d5471582351c3946268c495a4aef709641268e1aaef356b47b487b320115dde72d824b1efd3b760aa8edcaeeb076c1a95773801a35e292dc1d724b55a060ab817d104e1da2a89c721069950a62fa85f72d014f7ea8981d3255250a2688d07f1efe3b647e085411a22158c11d93de846f093c11b8e28a98f17d42fb94c6aee308241158da582b2369299cce1127da4ce41cc48a386b6228abb7d1d72d11493e9278d8aaedb0c841918a348f5314f43d4576bac5e11946cb44b3831a12cabb4c4a7233d5d9e0e180bd20a55d4e26a9752aecb10fc86957638b86335c89d973babe6074a89dc18d227555ceab98d252e754b169629032aec327c418d8af495e30c6c57855dd9d025772bafc47d2ebb11e425084e6aa2736c4a89420b84160a6abadcaf515c62ccca3a8b1eaeb31c84abd57579a424c92b14c3252c515d56830866eaea7138453a52c59c860e9c80b5153a2a64b1429b5669809259a2ba8c68d0af9473e0b091ceae9f055c47e55b38bf656ca6dfc8951c752b1e01a8dbe897b12f4563574d9a72371423c574b86020ccaba4d05306651ea612387a8ae87344cba152478066491aba3c5d11a515d167e4905314755d0e9e890532d1d5d06694917720c21ae2b9fd55d16295cf61968eed2e6d5cee93e8c0aae731a1c19686bcae6f1ca454b934b0c5a1adc2fa9258ae6b15648885733aaba2d0ab98c66b2d115cbe6c5972dab223aa2b95ce8721c63e8434b90b8991f08ac6478228ae53500cb414ba79ed2390481686972029292e7a98478947715b43494a13974e28d418e8a0c9407284c51d8a0328ea292ab93c68502d151de9a580dca8c7311c60d8be328ee2e2a5d3c31b064a2e9a60ecc1d253a2e326b1c11d1ac5300ea318a2896df2f4c5b78c0328ee2fba193c327063e2562b92c68b0621261e4d088f7130d5c8e2e086ceae43072c89982aaae3f072c904571d928e020c535571b92d6020c58c52eba5d644d2b8cc68b06295c5e2e88536ae2b5c2413351cf886212327aac24b047e3d52470d1cf09cd233647088f311de3d444665713a3a64ce2b88cb070d8a2d0ab87c00d0e215c3638e86a2aaff15242a6957f1f595c2e0588402ae1315c46fd5707a0c243e423c55039bd6540c774414782e6051ab82c3d521914dae9b58710ae070b541708136ae031c2437e86b8adff15bc96256fd8e160734248512b829200b2445d12b11155bee0068caaadeb1c0cb7a4d9b93d22c545358d9b16215be68cd86b49d6f129c75b51eda3da1adc3438230adef371422156f58ba21a2ab79c68304615ab600696acabe7006caf956f189661b3ab75d11104d60044a6156e1a2e2126ab6cd0f923695b2e135827104120cac0ac8dfa839f06fc0e78116ad87037c1cf56c184aa08f471456bdad6244b40c856b98a3a4442b5acda51bf55ace18d9332a94719dca5156b1822604340e956ad8d161c42b52c32d24b21adab50d2d92d3f0d14153912700d6593ab4ec06b045d54ce00d9532ad1f0c4c16a8314ad074ccc58a5681a4b24b62b3fce87213e0ea48714f4f9e9e00b2b3dc28f02a60d1438882ab0d1615e41175667acce24c2b37c5fb051e054c1a2872923361c42b33c31b12b159864fb8b4329de37449b7965d86362beaa77ca7b13ee2d24a778b42ac9f3694117564d915e266a4c2c93706362612aacc93b06362622a99c0112a6513e627c868d0a6d)))) (q (q (ReplayFast.packedGroup 6 0x4bc5208009025e12a413847419cb641b48408ed920fe1c066a18ffe895312a43808009081204bc0488115021e1d0490c85fb04f62ca4b2891a7223234e4174841f178715649b64741825e002425484090e0257dc0478115021e09a41468bc3046244c429287410506074caf9925509ce2222254d795001204bc2548a41822209c2254c009025e12a41384a17864a22ee18e8a1889ef3e04833906f09ee4212254c009117a04bc2f784a9081204540878269276e023c11885790c5208240ac94c30d8211142f0936d0122174c5d88a172ec6176425d976927be193caa88a412a5222ea520c42114820c94a864bb1af163dfc3d99064942f4c1c8cf44a98bc200249b68091011e22f4097800d081218843148115021e5d5400685ef04d24edca6182310e06285c2ec89e12ec612a42454a178e061394bb4849f09164f7a46fd0831db25e2c83f8f7f20da14f401d8cac917b04bc00485a30bde4a3c06e486586362ec22b3d36f11dd00262b380091105202e1eb90748acf30742b38009142e04bc20486c922ba2192298c13103a5002650b85670b2e1674004834523be2ca4b2193fb196a59ba004cc710a62002446f831b1179002607b812f0ace285c60e84090a62351c311811318e20024bb082850b3a202c33584eb25fa41c2405c7290d724834ba34009a3fe16742cb8729017e0ecc41c9661101635e4173800890175d8438c9551236618249ba8d6d2b424e74ba98501107620f4405880707d60d543c687ad057a4a74577caef063627aa638c567142e102431181130a62351c6388d6d10c647fc8d996c12b4131c60ac8243047a31c26b6c5970e525a6c6718cab0d0a007c0e445319a8e159c431812f2b1a1ca460e84090ace16742cb8a1701960324097862310ca0ecc8ae88390a625984ba98f331ada4cccbad4d6d8d0a3f2474b8d6d0e213cce56c8b15161e443c5354d478222285e2b38d47039e189c3158f33142e154c888828d23a616ac00991df2522372a50bcf331106285a799cd47025e159c313951b0c4618ac0e797410b3a10242968c8f2e62397e8888377002a4eea594c27d24312bc657889ec952f165c3948a96963b44c414644bf96022ca458e8add097e2caa715c321063228426a3c567183a344674f8409191f56a41464c2b8e521ae250bc12f183a0a3450b8900983b189c2b346258b2e18942ef8a979a5249d2432c003210241cc89f886491d70f7c83946b78e521ada471c5df2951159e471888311d60a1409788e3152e5d5cb94860901ee48642b39103191e22d22b3d7571ffe41fc72d8fdd0ace3f0254bc11111d5159e02c85630acd23e672a83e51cbd23ae47c88e3110623ac204812f152e4d94ad991bd243209f4b28851b26da240254bc8e3025e3d2cb948fff011a5e2a475c8eb11f3102409788e301ee220c72d907f1efe1a5c836965f152e23e487748ebaf2a238c9b295d1025e18244418fff1a22023494a48e3825e238ca3b48e7acba27da471c5df025e0374a54868503f2054c2048f4b11c6237c473947511d52fcebb08902979f13742708c2c97472284568c7592816076c27092ae952f0df49db8f4d16862c7c5718a75209e4972510cc0b16d62c54551871b09c25882501c1db118d24b6a4890969217302c5188bf323d62a8a481cb4313e22cac8f58a74918f1c6c93c48bb940628c2450c2ad17191d6654282ad14e904be2058a972aa204bc2d1857f2f560c5c3ac890b144224b23acc7592f562a5c097826104ca47fc14582e105c60c5c20585a323be02fc56881130c56188c204800905aa03242cf85990afe2284a6d8cab19c65d7c00e819123821c44338848521a6290c4818c2a914355442bf88bb04665a6c50188a1273a231c0ab837f2aa6490c7999045217604ec77a8a210f2d2b466058a3117462a8c5b58c09179e0eb438d88f709c20a44abd4759952e04bc132826123be167c2cc85a308165eac0e7931b0c461024313862b051a44c4a8d857f062e0b8417195510eb2463488880110026338c948923b0e225ecc338809519a6498a3acd79708fa5c1c23c84e70a6e10b4bd943ad98162a8c5688758825f2a5c20597ab01ee04bc06480cb050a0a2c90c81110812044c9a5826b03f2564498e80bf062e0cc4aa8972b075a280c45a959f227e3dd428d862d2d961c4c0c0834f0fb21dec40988c7033e13841ed8c1c918f2a449358aca825f2a5c20597ab0c1203dc09784091c56231c119826b051a5644898972b075a561c20f959f199208043c687ad057a0a3c5e1cbc30a4a14749ee4cc999923aca5e1d23b0026006ca789110918f38ac09784092636073c54b840b2f56174c2ef85e1050e1884314921904d607e4ac8915304d6564418b9551075a22d450196eb0d82231c5e1926b18a9231e38d91970fa6218436e92e109c249ac54843ad94622e8c9358c08825f2a5c20597ab00ee04bc463890b02aa0cc447e892c825f38ac54b825f23be01dc20597ab062e0b841718409022a043cbc7934b2bee1c041469131025e4db46a3851b0a3a074c91d814f2be64954a44841924c61c841d6526397fa518a1d6d26307591d665519281179d0eb652e89db14a607443ac412faf2e5d7c23c83ad03a604bca6e579789d61762bc7c10f022a1024048808f0816177c2f082872ba2188431497a709d600342ec89e12ec6) (q (ReplayFast.packedGroup 6 0x1ed416344bf89ae1354554440982620a1490c84bf0192032c05f801f03a200241a18521269610243df8317249e4ce42b386e52e965ac40c0933314422e8cacf47bf862252cc829452182620a1490c84bf0192032c05f801f03a200241a188db23fe414c3df855108125ac40c08521062e0b84927975f2d36242cad093331746240a290c7bf2f1245c400185210e833ccc6b64521aaa2148498284d5064253ba290d44923ca20fc41485212b424e741248a7114f229b4a1989ca8a4353342908a6a8acf2b44a7744bf822204c659485df001212fc98d801f0bc22ccc18b813103a21d040fc8f4d0acd1d0600f8009097e102498d8b290bbe188431485e1166607441a1868b0e220c54ac886c1062e174c09897a30e811d66a308e848e831d04acf9333195a1d6427088a0995b554446388a1914253ba3a0d68326662dac3a082ad2ae5242ebd2890a96675c940fc830c965312fc204828d226209cc004931b003e04c49a583152b220c4418b95f7215a074407b841f2e565cbc28997af09ce0eb466488bd165253bc59989f129d22d02594ccb504960f9c6f54513897212dc22f84ea87d30fa4a9a8500897f144c098801f03a200241a195d327a2102408781151652177c2f095d10c52188466b868b0e224ee404b8047249e4ce465686e50afa458c8e0936b19fe5c1c86984be995b48dc29395d30d164ee404b804706861c44ae88cad2e965e0cbda85d8995b1a2c1a187110bb21b0425d82e90c9e19bc2229551176232b4a77916d1ad932b67998dcd2ab92ca6004801f08120744098934b051a4ee48989309083d2346292923a8a27486414385fb03a2477c689804908122ca4b28841e826304c400481d1003e4c6c3df85530a251efeb8985aa8a271024256c627191d0bf62a9841e8263074431393d108121b241e78e9f083d007e28982fd095a00241a18687021a03240fe80cb20a6044c0e98131219e5cf43948623003e1c42289c009095a0bf4289973c8e832a8c2708c0a8a27002425686870e520bf40fe83430c461c4432291770b9a0a32256c40905fa07f40e8800906861d0406580c920a60b543df81110596442446881132d6247fc311862b2d7a1b24bc485ab22ba144c2a8800306120b6c2568cad2ebe434c9468d11049e41be1248e4097470ab45d18759030e2d72568d75321de5d4c5a08a75160e5d640c38ad08f7f0b540048741019207f4065905305fa07441a1811126965ac41899591030202fcbab82db05ba53bcba987bf227e000c6b6944914f20c944e547bf916a32b4baf8d9a8e830bf40fe81d100120b543a087bf263641c483791d2a0e31b24189868b20df154c64747bf8e82074436482fd1d3e4f447aa474185aa0bf40e8800901ee4d2cafb87bf215a4c6c1899591051a5d5c898841f0e823aa46b697af097212dc22f843e8f7f0bf40e887bf00ce4c2464747bf8012074417e82d526960b349e881fd23be462c3df80490a4a1474146904fa386107a688cb2f064a27b217ec28b081207f42ef82fd0c4e52a417e85e1001207f42ef868b0ba607441a18609050e4864688931b0c425d5c31483130e224fb436082dd11be3d2eaa894ef1ada5d4c8c14f33864257226b6cb41064a27c2688c5e1001207f42ef868b03a25d0cae893d1008e335c16682dd212e3444367979d0bb1344600483430c521c4265ace832056096486e42fd80120bf417d85e103fa177c345968e83a3002419581d0995b5d742754c1d90e2439a447c7152d2d0b4625c91b7277907460e8828b03a217842ef80090686223c04886270bde1a2c60e822322c60b440719483081218a4310871110720a1cbb34c1d8c4e50da447c5e10bbe532498d86210d1618a4b928313044655c20e8c1d10222223a5fed4b32315223e0e880092992032c06482d1111e167c84b85990a6e414c1a1834104ce1c0c11084092d6206348ba82850ba1223e06580c92992414c1a1826f26965ac411083110262433a2c1d06d1cb6016c68845138196032482983432a760c3486781312d61074600485130b06024403b951b00125e341a1828d27ce30749a595f7286e04540878341016e074c0a78307083e4db495c855900061114174888f08ce12d465181d111fa2ff2651d0d521ba43847ce863102853076bc68ca30b32167c72986d704fe1a2ca458536917b40ac76383dd2035160e204931b215a546c0048343290609c431185990b3e18ac14682670a6e44c42e687110612107c1bb918d05d210e495e84a90b060744bcd4583ab163b941f3858289533b644759080887312e422f93bc82eb30441928a36825f47fc1384009825e002465a94c9195a03240658c1d1f9212a42cf8599117a099c104815908721bec384868908120434b5891072b2205d4118801d1ada0254952863b05d135b606480cb1f92351e08996bc8873032c06497b1263a01cc9db90cf01ce10e48834c1d801204bc65a8cad04ce126c1428cad025e002411988bd095247fc60e8cb504ce044c00680bf0b3203dc90c8dfb046206040298d111b02566c4e74d11a102419472d8f7f20da151c1d28738996b0444656c4a9195a18ac3138409039e188c09780092992167c2cc8267051a44c420f918d22220ddc00880150462039c95291070cca0ba2656c4a9183a3442638ce9f2b51307631384a8948343e424744a98012) (ReplayFast.packedGroup 6 0x2cbc75591411d52220c94a4b2fa37636ac91b4b0381322cbc04c8241237616b404b808d2bb6344c0238287269a490c58191950aaa2c9c17449ef93de0dfc4f54b279d5248648ef8bb11b9a3442581d1bb09a747cc20642418482025c04695db27a202648dd84d3160648ec146852d28c2173c2e482e305c2043c201840d27421a145934b0389a60cb4120809701320a341398b031d37101cad44e2d80863a6a581c317011a46ec03b840d25aa356c1d68edd097f5024126960e875b50a425f83ac89a7134c12093d10f7348ec14685cf083d134e1718099066609048dd85ad2bb64f442ad828d04fa2c0c00884d3080e3d52269c72f081a18143dc4241a376134c171832d012e576c9e880992602101c66b91a726ca26bc39582410d6a1a1471651a785c60cb48d35301a3760c5c04b930126df5654a769274a60346ec26982e3065a02648d3d3b501ce178c488851b237a4b641554b27a43246d4869937889a702649e88b2719ae101c18b809723760b8c1709071050e47cc2694b2785c62c9a8a0cadf13e645045a24f598b0e2c2a68ac4e10d8a280a593c0772376025c046831706662c9c2d693010482345475495db1c592b7e1598ae713c62b7ca748ae89c5b0b848ca9219236a434c7164d1596da3aa42d6965b29ba4dbc15993f2964f02645938b2f850e4992593d1bb012e02343ce840d01320ccc1718ea9022a043c2d695db1a2a46541439219243a3d6486991a72c1e596ca6e824d165e27b459894e9164d537686383d921394c068dd8dab29e5025e04b9480a4fb1bb493e4097a376025ca6e9300aa6b16fca9a54dd935e371c9d4d3952ad14c068dd85ad012e4c0495195e1051a248494e93a92af94c0604b91bb260216b4abe948ba53a3ffa980d3d11a5a55a204bd48126020cb4ab4809705c60b8463d93d120e256b42e991bb2afa53749eccbf514562d9c3f28b9ca60346ec2d6809705c20b8cabe9778812f4f4404b92a3124248061fb93d9242d025e0348097008e4f448dd93411a5a19cc900860f05c64c049d0c72b0d694c066d593a109d64c0427352018ce646ec04c8333068636b4a4584070a0a4804aafd2ab0bc5522e6d6834300d2566404c91bb0e5e4aac2f1851b2742059ca4555358c3e2264915548b850e5a3c90e93ec94330c8418c8a18a547522c9518ecaaa5331fc74d81fe9e9f063425b80bd1e9d20e641c8710a9170f5ca4554f1a17a0f3c1e686cd1ef548be54789d7156a1f9454148cb91961ecc7868f5f245e3dc2a6ed2d91b560a1c8de82a6a4eb49d415c95eea9b746d486954cb9f8e100a558c4e9156211e2a48d0bd1a821c42a45c3df1d8552068048ec707ca40ba8f4c27d23d12e8e3438ba2a8e70c1ca3682e8a60b51cc98289f2a8e70c8cb67546d84fa089c92c546396362bf458a92f514d55186292851d0b515126898921ca86743bc6035429a1de0eb29efd09d1e8211648725379ab9638b274dc03b007e3a6a8d3cbf505722c423dcc0e705860d146d0967b0602089c3dc97829607576c9e882c3234e1c24ba14aff888e436a294cb0315fe14a456b535f89b2275a76ed33315ea2d0c76e89f09c570acc5744af19c562bc24d7c54f1b5616a2492d55f135d22b616188ac89a72494aca935f2bde134c877535fab2a4d7c8774925ab962492890d12126f14f7686e909b074642d227dc4fb159e163453b4dcd9b9a52029ebca77168e2cfc7a88b08a77329e45a08b49113e2c2a9b7cb35168e2cfca3689f2a6cf3c0c155535fab960ae493a82ad09be2e429a6d3b50bc54d16aed90531a2658348d35305864a2d12965c30705d14a76bb695bea4f34bcc8855275abde0ab4543526383ae04fc26f954ea48f467c10b51418e42450459a5243a6ce019c9b280e7055147a611385369fcb47a47f251958a5a465290cc47d08f2138c22151e9a18e21147a051df888a5d928ddc00901313e26004802528511076863841d2139227638d889c96531914594482b8f6620aa01cd2bb00723aca7c2cf9f0f664272758ceb11f0a3e241ee8eae9f0b0f541ec8eb49d633ac47c283e31f291aa635492ab23ad462e7fd8ec107b23fda8c1c53d2699084e01a8212a2db11449235141864a51ca487c2c3121d003e161800e8fcb07843f2414184960502691c0411a45447ea6595d68ec701043b151198b8224423e0c7210f81443e9af91e89ae314746b8510789c2596264ec52d193943fe1619106912f0b0c44b50bb8bfa4d126d2c49d08be14741e880230a3e110210bc2091b4907ce0f98216a10b075c96550758e364b2a459c35b11650ebe09983aea0e3170cb764f33868a46ea3f2c5ed0fc935b61a29140828300d40a04cad80124f5a452c2b111492f3e123911e974752cc87f4b298bc200240129163212e15f2568cbcf09b62b32510d2fd179e2aca485d171044e5212481d09b2142115c79848db80120094b8b48a19f9a2282465d0111fda3d8c77a8f1c914325841588adc88172cac59888c314dd074615b88ca82633a0417440098816002200fd1c109d1002600f800902621ca4b9c401f8c4e04c4004801f02c6057c0e88eed219d0746004801f02621ca40e581bb0386188c6e881d10686546c98d93d1051a4a442e691412e81007e0988009003e102619696be826304c414584088f6b188c31581c88acf44fc45a452198de))) (q (ReplayFast.packedGroup 6 0x2bc48d98cf5051a5964275924d27e52ec6013858320de090c39486b90d0a0024012859d2f0233d4ab9828d016221bc9268bb099eb00240128a970b9e0a1420f42438012009454b85f5001a1674bc0866b1af2470412184d185ba0aba121d1b311ce5d8457884d109ca33d211ec243047a095471342439c76090c7d94583804e167400480252f021ca42c1820902b2188c63091fd20c235e48bb85cb198e39be89f828c98c31ca40048025241a1ae46e88d292c2208aa2c1c0270b3a00240129781152e35c47ff8e5b21023f0411f858320ca44fc76c80ff15ab4ccc4b3458380123f0411f85290e520e9483685830d721a141cc83f722f9160e00686a7107245f2294cad512b9009e2c188830e824a7417786c90012009417a938703ce009c2a991a523a6425c3458ea906260c3c0e582bf226a47fc146862b04e64f9c9dc96ad08061c7ca2a86c118c214a2013c583253a002417a9387004e39bcb34d5352cc30684ad0950301fe52baa9ad665083d39be00482f5270e4a7473795a1081e38a4b3e4e6fab224fb4714c28523e5009e004858305ea4e1c44182eb253a1b24311862b2cc2146c29c9669051a07b4a9a939d2b42540c10080ff0f1239bc0138e28aa6b50441a18e112a6a4b547db5669a53a002417a9387110659a4ad0840f25aa59f6b2e83252cf70ac44f15669a8220024417839eacc3220c72994110012009434596ad061e597e16d82dd2cbd160e36480030b56474c2ae856f1ffe396c7e0823f0dee42040018f7f0a8e00d4052828f1f86160c89f8ed924760f7c05d90728b070ac42c15621a0ca420417a9620acbf477c5258d10a4df49bc817565d85622b9ab2cc0b104fe1742837d6c120dd58867bf94951ba60f5c1f0907320fa45d4698849d2da1587e0258e990199584613e8c828cb33aa432c54a5a3661a1ca52560d8aa659f2af7c3992c3e505a9c6d38d0405576e2ab83768ebf1c943af55d7831e4842ae9cc770a15572e00e9308a55302d4bbf83cd00364aa28dec4e3233d38fe33583729bcb155c8de4a199bca017471f48e79432239aae4c3d5203d56fe23c921928a632f2922c5cd0d9d2c4e58d9245162556ce10b977c9c235644708407180e2100aad4c1fb24864962ac6c009081d55ce381868111b554d62b796c2a9e7590c11b5251a4a24292709ce130f6638ea837cfff1c82090c7da49179ffe245c79042f5aeee41bcbbb825505e952be1f28e62a8e703c491a546d8d0a529211bc2372b19472e2a991ca9eaf1a2c1894e11a8220e647088577062509161228f571c51518e9068dd0a8531a141cf4245848a090c74253f386d2240a9e8c3d721894ed670d83a71f214e1e498832512d54d9623c847d090a3a5a641c57119054d1638885730d251e7e00d801d0f3e037a984c01b03224c4a980c68b061d4b4ea5e8862a54728cc2c48a34a49315442d352438b9217346bc5237825a0b4a32fc19101bd19669fd84908a23197c2888658a44b0784ab5512b829644aa17ace41049e3da211bc23705e946f62358372a34f126c8a89103091612342bc93faa0df41bc70d51538aa21c3217ac2f51c3545061f38e8688f7139cb7b847a897b131c26884bca0a3047408f9050a17b3cc479e84471e7d3b6e76d839e9ef34aac4884edda5a6280a76dd19f0ae50236046811101312cbe23e8b2f08f13b2e0c684b899f70c5c4008af0919b33ec4664ec3a38212d20a6c14d1a73003469c4eab8cd611f26e6c7092de9359e92482b9055a2812298c02d025b04b42984d5ba3821c42689c72b2dbd313634386b497e720e41e549df9e6a14b44ef4bb188f211f4b76849d18992cbe2508442964f20e41e848d3964e3b0c469900a964f2c9c1f083e31d952c9e81a83e51d912486951892096074ccc4f84adfae0252ba41cc5c72c211ee685e88388d5f463c9d882a28d530c5c35d42d780be0a4416b41359ba2593a094c129026913de1a186872555025e35786a8811b13dc04c8097011a01249e8936d1a2614746b3923a89ef026404b808d2cd246ec984936d25724f44aed80650a3a13dc206923b068a54ccbc186fd2422138c0c844f78f3a48ea267d22522a512fe8178241a0360f7c7634097aba202369e8808d0f7246ec12084f7012e02345b68b2f135e3aac92486bb0cd64de417394b524e90fc61598ad6811b13dc12095d3013246ec0468da125aa1c242ff8603081a49649a1408d95be13dc12080972bb6344c0238b03237a356c2938683277619ac1f884eb011a52548d984bf27ba133c5f94b0395be026404b9387243a09f40468d13008e0d1412084f72bb64f44ae991bb0d0e51b4a3982e92f0606449a1840d0f3a36542558c8d08f6477c51092fe95bf026427b8241237654d4337c287243913de120809727a246ec581828d09ee48ec5b693e70a4a240419c923711064c14124941115bd13de5818099048246ec2d68097011a576c9e895d309ee36846b392d50e1224042068883268a0c3c02382dd059a2c9a27bcb03012e0234146827d04e6026412091bb0b5a576c9e895d31a26011c5d88883237a3b6c480851b0a4e15e41e793bb080e19bc39783ad088a463c7bc8d41049a13dcba994ee97630a3413985ad1762193c74d85ad1b9a518ca4a94092772161c9824bb18ab60ba416691e8960709048dd85ad012e023403b8b0316da) (q (ReplayFast.packedGroup 6 0x2f2672691268fcb2f245c987e514c546869f682292b8601ac2014a5b84860c52076c0ed14b5463e95595bd0e2136666cc8410995732ac84d4c41825a4a925e2d53f08212eee5dd8bc50cfe31028bec3952ea145a62f685eb15b5356e6ca8d5a8e6717b439950ab9cbe123a323c6470fed1d7e54e8bf516ce1d7c4cb5097817a3f22843c563014941deb139224a0df5b4c2a58541215541ae5b88c0f17521f9451b5069a48e08b2576caed13d22c5c3f28ad8a0cf53849a44d55a62e2d1a26ec4dd09b629ea57fcaff1aa933ee26d84dd15512bfe57f845319f52bfe57f90a09ccb3994ab5506394562c4404089969f671bec7d9501783c217b430c44c5959a13145614fb38e061c2427c4edb82665732755c80707d939be06281049ccb21ac30b4e5f8e061c2438584f89ca73acc7c383d91f2533ee224909899571ecc75983e31f39318e2e5915c989f0c946274bb5a34239a41f38de6965300242ca44b9a38212e24a1d43f181116562ca840e8cbf3b6c00d801d0cbd241e546831d154d23b61e1868a868b402c72183a5202d074e06f81d3195603b4016434396322bb458d8a6b29462c42187c0b32619009e004802519f6241c2ef94a9120e178467d826f0bbe0d14013872d00120094202862111060d0c345830f1c222ca2471c3990736149463143a187421af21a2ccfb068a33ec13780092b12257447188e9a2d23b621e4c3c911d223b2471c28b120d202e4a193868a530c6c5da42cd9cb6202c8324027804e0b34004802511c6009c2944d878d0650a26adc3fb03a534a63188390941728dc18d8ba88c4b0c8418c8a0a8a5f1a0cab9439782ca0e5a013c2cd0012009431282cd0b46009a166c907001200942978cfb04de220c2ef85e10d160c3c16690971ca650441a18e0f0c52597c3884cfb84ce189c0134c6187ca39925e7c0ab2e152bbe49680ff136b381422c8e88925b26d475048cf9cc603fc770479980120094496452f8f320d143cc826f2b1200244ae89e9162a2c6458d871f0a5e211c3ed840f25aa233c56c47998c4e1e624f7c967128e25b47a8895a8f331e64294490784ce009a405c3a520d90e5e07883968f33099c7d9452984de009a268c9a1064a24e21e4d069120e3952121c1cb2ecd030612180c107c2202a121d06b210e0f5483b4027804e4d2c06e95f7048600241e48e5727da22d494e85288793009c9a580dd04860f24268929d116a5a9ca9a828524111346992907f1cb641941d4968287934fb445a929d001214a21a2d07f1cb60ea4832431391064a74122ce111169090e013934b01ba0024121824511060c4c0e59135270e4a74b3e95e48487009c00486091ffe41fc72d90811f82419429d83a9179e0a3c0e841bf88f2121c9b240c1a0ce0f6c8314075a25a0332013c1bf068a165c2ce80270e5a01d410481590c46318435391fd20c2320c16e96bf297a072c121407593de0d14013872d00ea030428581bb100233ec8d9836911ce136c84d423dacf624c2060c0c100ea009c4f78345001200941e493430d0e34a48d98af1080a35c4b4d8369047a2bbcad0908f06fe4f544b143c980ea27bc1a2802709a21a9c3968009004a46cc5788a970bea0da46bd87110d9a13a2060c075004e27bc1a285970b3a1cb400480250d0a50449a191b315e22a5c3318623080a141c6ad95ef282e0da46bd931480eb009c1a285970b3a1cb4004802527fe14b4202946d2d36030428581b9037606f403a866b1d5611cc095814b005a110c1e493bc8183009c39683450b3a165c4f78009004a4ffc6b8946d0a5a138c6c393750bea141c20295bf236e4d0c343969b088a1a54a5292a9034255cc13f924d0f320ce416d80c09b0f19ac1a240c198b64dcc7798631018127be4f781bf804e0d148c691ff0b3a4444146804f002a165c3968009004a4ffc29685f5080a173c2e68dd11b0e397c28581b9037e10e4921877c9cbf063c9dd4d878d0a505c232934293df361c0138405068a397cb4d89ee8a533ffc0e8c1d10a51397e20286230b2e16743968009004a1a14a0b93430c7e45dc6ad95ef1cbe470428581bf1af1356e3429623287a07346ad4e5f873a57bc008801b093a03344804d87804e1cb420283450b2e00244f78399073a1a1490a801b105e0f3448049ef804e10147374345804e0d142a98009004a1b2417785ab23a6425c2b68373227e444472f80131b0d0d1601380091f6645f42fd84052c8a1b24b2882ef004a220c94e8ea925e646948e98551068a34441b482f51cc6423c9c3808313dd0d161a2906f051a222414f85072e9a463c88551a591060bbc36482ab1ca6072c7268313061a1a2c2a8918f1a22477c025841ea31f052c90c517d8d9200248be8571045a006c417923aa2fb009c7d98883253a00242029789046e4e1cb3e95a09f67000c7d9506f90de587c90c4fb3804e10142d5856f1cdf002472d906520da0e94b104e5f8e5a463c15581bd0a16138c3674a41adfe14dc8d68a409a23578c6884cf5a0c25a2a4a1c3210646250a5d8c5cf0519160e2fd92788487002401291e92411009e0048025004e5e04121820902b2188c63095a90d4e320c16e96bf2e3e52f2121c027048600342ce8009004a1ca454b85f50b0648346e8852d1cbd160e9218e6e8487160c0138009004a2a5c2fa872920de090c9068dd11762) (ReplayFast.packedGroup 6 0xe9c78f506f9ed240b4720825321a941ae837906b039d41beab9832b20dd43568188f211ed2559c7f7506f839e155c88880111bad41aeae8826a9f1f10c4b8146418c8251445a34f8ba466073a778cf3f21c2114486a4eddabda3a22716c21d2b7d33ee10e910a97bb442c118482babb6073a200c00d1b95073e0e784010fcb09940464401839e1004046476f96da5de2200c2e308011d7e00a940c8e8f41bcb698f8f0a7a3e2a200c2e1050e0a2c3a3832b039e46dc12f932d062e5b346d585bf0e0a3bc43b781d5251210043af8091011e101c7a784e70ce51d7e3af84168edf49949d94755950e2a4c55e947515591d1e0e7825f0ede3684b6682e1065646dc119932d0ba60c5c0888115021e0a1c3a3960f20de38b410087910eaa20ac23e84bb17ba138c20389e101ee0034b2d974d29ba1b5c04e80c70fca33ec2c38edc99f74bec50147e599f61f9462b4cfb8b0e2f1c9358a60905755f419591b7062e20ac9f9922f19d613849ee482b821e0454088808f012212ec274818d1056434c24e8b5510ff00346e2482ba45e33aca978077001a20ac0a797829057280c47e86c5143d1d1e2e9906b10fe4f6423c847d17ba101c28284e313c220ac6bd8cbd08fe1d1cbbc4bdda996103243fd5ad19f650fcab691970d8a1f4ca118bd28edf0b8419581cf236e097c9968317082e4f243afc0770ba61d7c23e84bb261a55f44c593211266293c0aa81e102fa1c543b784e310fe161c44892e726b62f723afc75f226e55f2b0bc4352e0544de52793211f72195438a8a4f1266262c0f0867702aa44da996d32d26de073ab09c18d0971584613d95c2a6df01a4acc532d85c64cb40e7811100d236ac1ce839f080e0fdc17081bf2f2d4d4e0df84eaa65b073c046825f082e4f240e780691b560e7c0498047279645641718d2d265a4c34b088d2d0a0a141c9a98479090a191c8c7c00d231d4cb6996936f2c2319cc23e93f31f714dbe282850726a611e4242903aa6a713a4ab48fb921a64c560069314a65b2044ab451d597ea16245fb51b78662023248dc1530566246a7b8c02510de4752151c0692795073e0e782a32b423dc42b7932d2c753dc60e795e50545073e7b891b70516073c674532d86624cb2822ce4f2087410c1d29044a36f3dc4151828b26a646dc7b88331050e0a2c18b961126dd4d4e0f58407022e36ac9a951b7854646dc45a561181ce47cc65651b79ee20a1c2e984152c220ccc9f682d51e9a57bc93a840729de56548db93d6ac230a1c20a93aaa80b10549db4f71a80a3dc48949404ac0b00347bc560184c21c32afed5cb045950161519405116957be6c59338a80b50141519573124e5792a02d573275528762398a1d08854eae98b826aa6434c849d54415a3e61052981d61701de03cc1cd4fbdac0240ca20ac4152b22146ca0242a3a6060a8a7b8c331135d1d1e4158fc51fbe1d1c8474e499ee23ef411c8e48abc7249c56e8b2d14de25842f681d90c31577e0de850aa60724444d783312d8d31262658c48a2535b1c488503b801a4aaa7d5c10d2605287650e847c9dcf0034b164e23a2524f9a64dd03b1f56326c7114e6b9cd603fc77355cd838612e2ae1ce4d054956fe150910aab2708740164ea39d463c8aa69cb491682136453c546d84b2093470e5247882a4fb2838ca79018a25aa151c2e305160a8c2e9831720e25154a36924729a551b6135832b28d950feab688c72553303c1598b70a0e30a1c151907105c209ac95482a5054e50fc0e587092b2541c68388dab232a0a1c15182e10ba6557c9f6822b045a1d7c754801d243156f612c824d1c2d562679f95e721c141c6ab98dab05160cac1708231003620442e9875f20e255a2751ce0701fe3a8a4c3c987127155ce143955fa3e61042075ccd72be603aaa9fcd9d266954c652282bb1275538662b82bb1391534e7a69016a94b2d9c8bf8bf4a48f07ac08b80e5248d51b60f5820902b251b2a51c72b2df151b685691aca8ab07acae3543f8e560cb494b96a0a87b1414aaf54299e22374c79853c9a5aa368420852f3a5e60adc15c899ea02f2db44f48b17202e2b629e2d1f3196e1e729dccbf50576265a223d5fd2046111c804475f902256b43af4df5806e01046fa42a3850e0a8a806cf63201a094c71d5387841205640fd829f043a09ec29842a385160a8a9bad1951b561554b3b8b5108054d968048dd31ed14c9669c948ca62f534c9f652f392ba0aec58b51098226577cb584f97893645449db4d9b80b64f12655d53118a510568f99591112e581415242a399560a8c1708dab09d60b8c19892d91b360cc41968df7243a10526cdcf4d1b3532ae15182e11a7e13ac7cb84eb144232aa7cbc903125a0f8c79f907b21c10a8e151833125e60b8402882a304d608240ac96cd0e5e0cac171847d08f2139c7cb8fc71b564654216979d22121a4c3888f4f2ef208740ea52f385c20a8cb6692f305c64c364089778a5e70144135821d05c611f423c84e71f2e3f1cbce8e4d1e9d0a8e1518f4d062e5a0a8dbcf5107e10a8e17182a3065a4b6420a921d236d0a8e17082e308f211f402893c92d9a1cbc199830106064aac32382a31f2e139c7e391091e9e5de41128b6c85471cbc0f682a32553249cbbc42a3aebe0a8a923cdab045910568db91f3082946de6d5822aa35b36ac6fd51a5ac26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a607b84ab09423db4222847d222214e47c7972b1f2238cc70f8e791c1239441ad80a9007e229a7c8c0f7276a08043c7885f276a3b74bd686d52b793e3eb958f8f2f5a0f6c8634f8f874e5eb41ed90ae9edb49b445a4737841203dc244c73709113d962039591022604340fc8009219e08c46e2851b227e5d3486988b511d931be71482010f12205c7a38c6f229a3fd27a3d013074e409a714cf6d074e3d92244c00909111a4e0df8009081a38a4198832b037e09ac18b931704d603dc5d380090e5e103406480cb0226043411981d51f563d1c45a926d2222146c28e851f046237ec05c83d100de02543494f47801253fc95484d524893c06b958f9f1e223e44a958e1a9d23417c7d48e91294e43b221ad0eb20ba3a2c7a38fa500661e5a219c70504830a1490e41bf8482571c0f580e704d60a3c198931b215a08cc004828d0e5e10cc24d9665037e13ac21a9382837f0a84198832b03f206fca5d90ff06e23e3c835443581ee2b4427590df1e02561c21a8eb58c220af221ac7ab0f1608047ca83df1d6910ce120828d05aa0c5c07b8ba72b8e07ac004840d0f3a4f1424a827d2aaa571c0f5826b043e0a3c879931b215a07e411980f72e56586422296ed086a41ac1b885370866217425d92451dba50cc7cf8f4121ae07fc9e0914ca8674ed4308945ea48b002407b87372865234687c97028e6f5caca1093890c221cdc02d90b6848309ac19590ad051a4f9c12081eb022e37ec07188d0848309ac98b924501ee0904b95524584d64c5c198800903aa0ee42064f2b98de4534795510989ce20acafc4fd1ac72434a1cbcfc9072e44223d4c0330f512e7e8158ec707ce40ba516c645248a1c42506c5610ad23f420aecb9f145a057450652f9aa9630a2476cc9f294a2a72321c8ed1b99121624285770c861a4a2c9d2f90b2557fe8818e02a8df32bc20f45738ae60e7aa0ec3390496379a806c3df218d379ea0e8de69cc30b0c17d82252f3e1932257ce61201907261f88b088173100c05c84af039135961cd83990022359221fc43f05d14756aff946f23a92fdeb8a8270979b146c1cc4b9d973a2a745e68bf6aaff304418e8ba8a30b55fc8c2440b88162c040c38a6ead2f07e4039802ca17f13645474fa79d1a3e9c85f869721d1533ea8494ce895f12bc1e8568baaba2a8aacdd3032789544ea8995952b3649d2b3dd5a126ee5792718ce3110ea39d2b2fc3e12e09596633593baab1f2c54b2a8c08943b1294bbf47e389ce28722a4c5490fc50b2609980b909560b22866c00d2f051d66ac7977b0eb1135e93a84d72b293c0678090e907be4332a89d68326662d0459f95132c4f161cb1356558b1a16246035649a19e4c6ab17cb170bb62c6ab10c285263556f637f8e4e96272c3c58b8b1314d53d6627d8d5503b6465c3e887c5261e4a047ac54538b7240aaa14d10b163613845354eab9d5620f27c2d0cf022d39a659f85db1685399e4b485db12d9348e65e945308851b9e3738d229c4f1bac44741bfae0e06fa6dfcdbf112a385c11a8e269cc356f473343379cd20cdc7304de79cd239841ef8de68863008c21897b09a471d1c7c29429211e42847c3865328991b9e6e987471f0a50a47c88fa30dce348a9a2c21b25a940a674484531d054086ad69364927707840f2893a892f408481b849720513706904969d054d058e3848d8b062a058c6e041bf837e11f49a28478a11b0d5c1ac908cac3f017473e561989d62b44afccb232f59418600690609983330435055ed89c2553aaf1c00d21f1564e84b9622a61729c45018b36a5fb085c118410383be040a67ac00d19e94b86ba9959314f52cee0069754905720ac9858acd09922b0a467c8cf20112c8eadf902a81670a0c7db80b32e752b4651092fd15a122be59d8b49164622bc5854ad3a5c22b4c26b8c54ab7f3a0c07f8ef88afb1c442be91c0a68b139c24f9344ab27135c5a155738446242a668c29f19a155c6b549002aa6f41f476c83e320c953761218800a6d33bb49b44baf864a2eba7b8c82f1ee120ae26b882aa99700245a84ba3865a2e8a9b3c2c326cd45f6300917c8c8f1704323549b8a565e026b8c2c31ae15146195808ca87f07f4a4d542383f657e2495c025001224aa494c025001224a2478c025001223c2a06c1cb2c9119e638c8678a7b30f6cbcc42d1a3820b425aac09116a910e68e08438a7671724bd953698d0e5a9283ac1f92a6d242e0fe95708c77154431d44c583c241d2260c90b282112f626084bd0989179e2f385e90f0d425e0e181cb212d4cb61218310a61b086ca0852e79c9a4a2678191269cbf1bec72f522f89ba28824f1c9e3064a2b9a835c27b2b25405e4c680c5139d185638e86149893088c134482b89c2312232fce7d00ba37aa007d06b066226bc944906b236e0cb4198882b004a073c2ab85d3062e5aac6d59195001e37dc7a6865f245e578c23b9111082e0054395850b2c5e06e4b0c465f9e9a4da42ab85d306e6105c80b872b0a0e138cb17865f2b3d4a260e7855720d60094198832d124e003e2f18dab232a35c4b2a800ea45f3c848188457205510d60118137086a0f428d0d1030f3a468289bc35900b6229a835d129039e155c2e9831720d6023419985e31b56171416a8411222200448f98927045a3d346c59017073e567a885c4fb09c2355278fcdf91e4a) (q (ReplayFast.packedGroup 6 0x272447b894482030b84879828705aa003c31480250bc2177cb7c8621062e174c19982eb2d5a1b0418a840b0202103c8f9875921aa27bca7791810c25102e2f09247004a0bac8798051081622d43ac81d121a908f623e864708f104062f092470bbe009431486212d5a1b0417586090ba6592c91980110eb20404535848912b904063ac90f321aa3b74291823d241206f428584bb099a020c08088c713ed13364b68d9d118d08f63ac9069047a138c04184cd2bf1148e70d8e4f2ace3812266c96d09c2251a24bc995132259344d14315801e17842ef80250c525be4199868b05d60b84879828705aa188418b85d31e9a0a9c18a814f092e53bc4f7968321aa2c0c9388612892f003c2f085df004a18a4b7c83330d160b5418a81bb1b16188414382a71e9a5ab436082eb05c243cc18b85d3080a125c2858051097648cc271930b115e43540e8823d03c25d3c463808312d9102e2c182272412458c0e2840a892f0a9c202833308661a2c2be8bf314b5122606283039df637ac77f8eb31dd2146429e865284570c0c1154435a6263dda205d0f910a90bf681a901d07be3b2205ccde704a60ce2054c2fd017202a41b8c28d06034f9c20f42fd817202a40df833305aa0c5c14693e704e64c6c00483010e5e10341b8837505fa44421b8d3e70022004caa3923b25220ee429287110d220e7a17ec51b0a3a0dc491d801b045a362c18a8c6f05f90c06856951b001207ac20387550a4a1474bbe83731e9a10e45898f59095502e605481bf06660b5400482c328aa555414690ad26361cbc13e80b900a2156c345831525a247a44689278817302a4146827d00125154397931b215a0b0c0df83330eaa4b543028303044e1c4418084e709d602e48e04301a8aa43cc0df833305d60b5400483010eb2504c8378ad10b710c060df8333051a09f43aa92d506060024a2a872f0c0a1c44113931b215a0b0c05c963f0a6d02e61b8919d2c2e49e2054c1bf06660b54065810d02260324054855b0602102c0df8435080e13ac05c975f2d6110d60048433116a1dba205c113021a02fc0df800908fa10d445a93ed0866362c7a6840707fa102c3978fd0886b2db479488ec88674fb4af74301850a0b0c2199265243a0c0c7308f0281530a1406480cb037e0ccc16a8c43062e06fc93680a908be044c05f8009227e146c29c851d0a465d24b5881811b2a32ec8a884bb001203dc99c840d09c657f47a68b13174e002493a81c9099a076c6c282b30eea1afc5a240b980120c048298f4d119902a605f81bf062e002489f85232e925ac40c080a927da3d34af784072a2502a60df913f0a465d24b5881810a3a14e428d8445021a02fc18b80091c4a10d40c6953b060602a4203872f017102a6244913f0a3a0f3c004852316da49d46b380a9010e125ca36858d09c20ab45c94497a6523a2c1ed8e788153063402980a908ed10d6b58811305d600248208d472bfa0ee408c81331b163d345898435258a125ca148e44886b002407b8e29221610d47d34e29886a3a42712c0092a1232ee20387592a25310e14280c90226043406581bf06660b0c2199265243a5d2411283031cc25ac4781818d0a72487492091f3051e03dc20a8ba7001213343ac8b12899b03dc3ac84cc886b002421a89f3168a2d1ca748b34886b176c3088a7b167a132c21a48578116215c65d4c21885a20aa5aec2b316b906fe17081be977708cc8104337a0623da472093eb1f690bf638483b8837f06fc1988261066e0024b638911051a388c3aa92d52476004c17e87eb12410bf600496c7122207541dc856f05fa16923aac009081a32b4a2a97a0872f56849b24337821a06fc8ff83310656098418b80090196032414282a5066e1cbc1cb84eb15a25e948708f3f205641ec97c4397801210348ff96c71222336cb6b839714761f8c23e96ed2f3a1c440ea926e872f04341cb4337a3fe0024b638911080e4574937810d054a2eec00496c7080e457448891ff19b65b5c2bf83370ea92e761ed9092866f03240658fc92d620434152811301ee30846e290cf0882014c250928d188638945ce9029066d308600490d3091e54bc33893f11841310e00493f319d654bc61081db09c251acaa48b4e8eab101c089810d23fe02fc00496c71222336c2bf969b2c5a434c67588ed157e0684368875498432a3c93589d69777044c08691ff0012336cb6b847d2e9a138c867921902ca351a3aac00918421d54a0584e103b61f64463877b0bb64a2c5dd8cd317c91d56004875505662a2453e926b139930860048e29056630845e39475188538a65048b5724d62e4a637d6c92221229e2ab81ce8d272ecc617926b148906fe0df828b0012073c4538557215a09ac34985e3262e5aac2e085132211229e2ab873780124d32349c1bf03d6002414590ad2b8e09ac19591ac8957438c8068efa891303dc5d341bf86620cac0df8113021a09ac10481f9046603dc34984072b2212ac147821d219e371409682850866487438492410c9a3c0c29c8ba701ee1224266c4cd2e561cdc9da941f1d691336780972b006a50cc7f28edc892f3c7c9628e291e8e31bc0198d5f099a353424b47379c66387c73c8e09108a3a4a255c26b0d26101cac881bf01960cc41958113046603dc16a82851eca014c00e931326122e9c20395910e6e02a47b684e308ed) (ReplayFast.packedGroup 6 0xf8483e48ed9e06551a169c02d04420b4a46ac54727192346134808c919b0494b5848af84660234bab4071839601c2446c7091b5a100a435c50708f907061ae81c090ab4b54b22484d8576116a41fcdd12e4d20ce0c7918d2ce52096285872d08211036ac6840c901f003c316480d86564ac20a2c633023a05123fac2b906420d4a3b7c15725d11d560f08675064a31923a3c0d72d011c3e0ab95b68e0f17ac10846e7864a41da22dc1df01061c841929637267d0e0e30c87d90eba204c9d6810686c30d848a2415b811a024422d85a12222056a16bc2b32ab60e0a10cc2b3070621ac90d415b811a116c2d0800902b64e5410c81c782220a320adc21902220a3410c808d04c600240ad840d25aa0454087811108b6168434a808f01220994119857f01ee174c0e396cd16a224448ca94dd07721704b46860f1af2425c955848f2f061c4c6e281811d0206340c8876f1056110404e82e90ce63ac4222813905ae38d40638ed31dc63c1431988d485af541c16b8caa838f00240ad840d0e1e0ee4b468d7b038e08640878111011a116c04780912d9a2d5495087071e9e13ac41587f484330234004811108b616842cd87471af64fa4373821918e632a23a3c08d04c600240ad840d08b616842cd808f04ca1d543a381fb001210342fe86fd02222d4444493ff09d51d1e0468091011e098c22d859b0b4200240ad840d0eaa07ec08882650e8e56a4b4686e711121dbe90684e7031a49523aac57d254e1d1e71183b88dcf4654a11468b8012178a22dc0092d8e244422d808d04c600240ad840d25aa0444132828d0dce4f9c1dc81d50d151b9e046811108b63a7c13296bb12011a2e8028ec107be3fea22dc08d04c600240ad840d25aa044474f96c704ca15fc03b868b051a1b9c22d92d50772075449046e7817648ea345c0092251116e1be9785001255445098d811b22042a176c45b25fd056e004815b2d8e244417646479d360a322ecc111083d0bb6203811118e20a320adce9f011a09942cd85a102b61cac2038009178a043c006808d0122023c0f582ed226207ec39580090bb21b5c13f827b233634ec9a145d99b8a163eb0984e885db07ec39593ff04fe00b4a5c866b0e165d320adc08d080e044414685a10012024494293952daa564c0ad40c78076560406342d78e36076c0ce923d0ef21bb492592fa82b70234088828d0e5616840048407178a178c27b85c10b622d448ca96d5272a098c9428e9f021e09940f5808f012208cc0068e532ad257746bc858f09c65d3465e86d7013a056c8478ee907b242ba0adc15b1f8a3b8416b8fde82b70d543c48007221a1ebc176827702b63eba176cfc314020f6482590c305da3f2a2c7c00d2c5a3b2c345445b8b1e51e484f41e38012078c22d896a83c7176400481e315a9176600486951015116e00481e30e5216520f1c00903c6258c012872d0c5a17dc2fa845b12d64964b39445b8e5a18b42fb8009269657dc72b8957080a257c0f1896312da176422d89648bb3455440688330702251a22dd21512c2251c26d895d06d2195432385d908b5191e41287db085624c22ecc4192911078e00486470bb218b40f189308c8f002439491f712ae18b42fc895f01c217d42f2949b12ba203c9b489588bb300242f2896d09e225ac38a86750bb22134362895a8bb300244b585f912be179441688131dde25720f1c00903c21824389872d0e52259c4b5880b1d72078c6858d751dae20fc019853d105250ac9a4458f87c60f8477e457d8ade337a207c6b30c5616b211ecdc514490406271842d242a142c3819446801f0034674828b05c6003cae881cf236e18843148609047a103ca288317013208cc12f92d505c20a1c080847d2f4a2b4479f90e12056552483d8b78820313ac7e3844502021b9cabe960f2cb610743aa84cd07b20e8c85744cda1423f7c84991d91f8903b60768069080508f60078c5d05c6003cae881cf080a17842ef86210c52182403b8317004a1334119825f0ebe456466b82e105aa191c27c8e5f047a15f490b855d233e163c24f85d88b1f0094855814f21a61d1c729841d2a521e2c88b858f0eaa414447e8d4a8eab1d54750457d891615f457246478ebe1d1c03b888d0e225b6432390d30dce394c20e965b2a521e2c88b858f0eaa41446a58d5f03c203144d6944313491d5679b83d91e611c46b8392188d7f01a496f468b89d21762323ca0d2a4642da291d57d26c91336046800f85c6003a249c9fd056224e2007c28b001d12163ce8403038a06f40e584932d69102e7f98e3704a63d7a181d17d2381040623c823d090a1c42007c2e1004a003c30486290bbe1784b7c82d5050e0404119832b04d650141048303116a1b9c4c3902115de233a181c209280a08cc31480250bc2177cb7c86092c960044266840f07de47cca618231233e12542058303130e03144e98aa3154e50d4546440ba4661114879959f1dba27e4a90840b03fe57e43c496472246205c79590d71cfa0e3c85844cdac96004c0089233041250141198629004a17842ef96f90c12101466b84cd0606261c06289d3154e49ac54644cd888a0824879959f1dba27e420595f9099a0a3ca9081ff0f121e3400387ad1c6203fc15e44cda98646f4118440b881603fc70d8e4f1c0a12262a58d6288170c54270892f12aa23dc4a54315931e))) (q (ReplayFast.packedGroup 6 0x1b1438d8d3b062e231a69dd35b2a9e221c09c87c52f0e0ba269bc1df241e4ba268dce0d2455342e9438f7e80eb0034026807499a30874ae14a478d625512294c529064a0c7450845298a52291a654c5470a8240e25d7ce8b082d28fe08c93ba941f1e3c42f8ca8900f4adc6d947e1975e283c51f41c18ac607022c9c98f28d6272229fc059006e14fc2b183a90b251f260048099004d1d8e0b98ac68da315c4969467d9b961af2305c7252ee917ce07f92288b67201c3e94565801227ca2afc1e312d11526175964280ab150c31980330a922d548a586d30da21f7c02a87e0852f0fdc8ae41f78cfa1ddc3b987bb1096159417c40db801216b405440558ec6346c0eb87af2416061c9018633023a07dc22c804106ae036c19f85b70f0e0154668855f278d015602a80a30e61036e33b8155023a07dc02083570f921f2c3e387bb10f206dc4278d4f284a036c2af860b0b660a5c2f941f5830e4d6c91f94e5112207d402a81b6954f355458d4767823e1d9a546caa728d62a32668d6e711025092588cb11056e265a648cef108ae112c86d4bfb920641ec22a90e0921300346d845498a9224225d0d6571299215e1d3805b10ad277e4158f3e91470cb4400447f9b4a117c1bd8013002a277a213d0c707be3bec1c4d0c707ae0e2484e43bd919a5232127c24f26f50e265d0838918ee3d021c4cba1273643941c490d708be49b21c4cf9f218e2da422883bd0c62047c01f81f106b6333445187890aba205c398842700a611fc1c4839f216d2e8686383db21b92b1e9bd800b158d2db60008ac6919b049c466886e96d33244b574b598c4e52a2476ceed1a151c2e0fd88ec8a6b14fc69b44358e1610d2218c015086110de29a84368f2b00343ca40718e1201c25a6c2a129ed01ae0358cd0914f056c04c46798bc2229a293c35b211908a6117852703f2146c9448228839b0734a06433589da19e2179c33505e527f6a59932c93ab5b349ba43a199c60e82267d6fd099d22c616192e6886f149c21b481183f647a224cc5d3247107460f584e32c29056640881d100122db495488b102b25444192951924d6138424c89d506560d8a4eacb4d1749126600488b1064a07848cb87d90f9e1f543b694e717f607ac03b808f2e9e05f40a781ad080e2da42bb931f083212645d0891b86565cb2408c1d100124aa445881592a220c94a7f93ef2a310d8e00180092c1609c20acc1d100124aa40ac88110c9e53fc458866b17f6464c1b186c517a120460e8800925520564a7f84d50e3622c45b6833106c62f4455281871ad60afc17481391c690d8e15985db15023d445ac415993aa0744004881102b6101c5b685a10b361cac0f592a90e3622c40f0891b06c6193c353850b0976099c10481591ef234ec921828d017e032c064810d05ce41d40c089fd069e562c18d8d0b0bb62e924fec7d90fa61dec430819f13fa1b7a1b1c9d503a20024408815b16da166c0f5891b04ce0d8c06580c91a1608c49a1801d0412056439586812776142c6ed84e32611342e343834086c708240ac815b03d642b41b18dfa93fb176c55249d583a200241988b6c902307440048b6d06622042458c9fd056628ca408c1d100122db4361c271011e09a4249c72b0d7a344cb7941d1804a20440e886c3098a27548d588b10562268c4a694eb092522c65408b59098a27544b991ab0e42061c350488f89b21bae8528f51113e20f42e982730eea3dcc14644c5898a1bac1588b708dd713144d1469d8b460cc4a6344c583a2204401286eb129a264436281870d3a4a3c19892e5092623644cb864f09891a763758991129a076c0e8881109c225cc458871b2356124c192842b19f21a743ec87d1027a19443bd87c5080a061499e89950e76342a375c2b10dd62dc47488b588dd7074440880250d874a3c2d1833101b91a76390940b0d86223c3ea85d30dd621e4299857f0d393a4e2bf82709d23124c8d581e505620c9499a87d90ef651045404e8b8bf21032740c04b00e939e618782828bc7229c2f14e6d8b5a4e9cb1d4e6181ce43fa2bbc48f091a15dc1ce4e5384660232728cd3d039d302639087271811391622294da9b8b11148698441a746127429680b5088239b46e24e3787ee485a42ec85d23a138ce1fb8d5095cb170c24e8f3529fa008c2208ae50a3e18a49ca4e31a16239f41d390d68a671cb42994e29872a5a8a181c30309f12e9e004800e8d130a1ca0244378d1210da485d17112165042188c1cb06225a72154d20905522e9c1184e2587c2572270dc31b176d36b605892009b234f2c6bdc06711a135d6981879c837f06fc13842d3825a48dc16983072259358e00d94309ab300340df453183fa4fa405d85309a4f07e40968307290e00b2685c1d72981337e27096e2997757cc187422b8e061bec10b822a995318c46ac47f58e4a0c7433b93611ce1097604381e10e4a162c12e87f498e70b848694c71897207141558fb698cb11cc1bb847698873ecc2454bf3850e48225d3c59904e12d5622c91a29607097c046473984961ce2577c1672809051e127814694b716b48e98026846b158c053878b222e1e24886854d046a0ea469391f10e79289615a8652941b4fb414484149403098c04646538a82094c28c83a70ca527be24e8cb6935b13e42b94873857621cc73849a5a7a2437a4c3d0652102) (q (ReplayFast.packedGroup 6 0x1cd239fc69b0fce343a391c72d0c591a7606f839a833f4de448f828f033d0cd634e88a1066a054c34e825d1f724a3c39180dd06620cd2391c69d04ba0cd4354c8a10b463ee234ecb7f0d5215fc34e8b7b04ba25dc76286d98fae219c2ed86168d532dfc34e8b7b0e4a09744bb8b5b1d8a1b143e988610d52193c2ed86d88d530cd435487228d3b0cd439189ff06362d3c343832115ba0c5c0a985a311b21a74331935d1892458a391c25d12ee27fc0ef834b0fb21d745b38083020a031454146c398f21a046154589a3ce46a222dc90d267d0cd65be825d12ee2d9c4ff8335109a2dea19ac58916fa2d9c12e8977066a2dcc4ff845b11423cd43968f75064a51645bb80d70e421b8459d87230afe44e436147238e5a3dd4304880f04d252fcac888de8e3f037c67146c392362d3a19ac3350b132de412e897716fa1c7c99b88470fb62de45be89ff04ba25dc0f38f58866b0cd42028b7a866b09744bb8b6716fa21344ff42a582c2433a12ec19f066a00249bc886513fe2dec12e8b7d0b121b9a12ec19f066a00249bc886513fe0c845bd92250faa1db40f08b67010e09740be87830412053c4518b4e83df0ae412e419f90ca0cd40a9819f03de00241528a4506425052152ca2110ca0ae415286e313ad0a9643283211ae507be36180091852290c1908722833f0234073800903de449c0cf85e5153a2ad44eb82b90e7d07be1429454833f039c04681eb28aa032c06480bf224e0a9437e81ef242212ec0cf9053044a0634ae0419f83b600245788f330302067c3ba87d320ae465c61841ef81ce449c37e81eb03dd219619a800915ba2cb44f6872503c2023453788651656515405f8b310bb6138491f8b0090cb29bc0048b2d1662176c7a88b008d8707a40f08a428c0717fc92c4501825a0ba219ac6c320a200240a98603066a58aca0a43358d86054c301955120a22adc43283350a020c6c85f8e1a8a034d7c52443358e4a14048e2883b107a1dd44308a8f118a292450889d7143e0cd4306935a951f20f4430831b1c362a3c5cb8eb126b521964328a42956f5544391ca210e4a415c3ec87d3108621843918c2d2a022f5a301d0510012180c3498529156e29244eb8a1f0bb6345255bc1e120ae1f543e9887910c22adc5e588ff151e2e5c66f8bb697972a7464f8bcb17f2138475f4ab797b62adc66f8c328c07039c0f583310c0609f47958f4f025a34e478f8da08d870dfc6758eb916f20cc43614ceb96fa00245bd8b670b0e27fc373832500120dfc83f8ceb1f16438a675c00916f6176c675437f82b60dfc65fc2e31ab10dfe75c8b79080e27fc5bf8cbf06362d3c70889ff16fe32fc1928b7d16ce056c2038b7306362d3c7608b7706fe1a1c395800916f61c940f0960515062d6c2ed84e12a9e05cc7394cbf80122dec2038b730bd615fc3928a830bb632fca054eb996fe27fc0f08eb9107a21845418b5b09b23afc758c5d31d6141762ed81a09c0700240ad8d590b591e7e07395911b42380c3cf9574a0a3039c10d832b28723684152815b2a713cf677e90df07ba4322778c3df203532460c3833c889332447788f4508923cf2309c26b262e09c20f1d5950c26078a220c54b22d90036006844081b7003406d467d801a19f2466c00d11993a060068e80a097003491b4ae5801a2b92181c00d060532ee0068cba855300341544d27801a349a169c00d05a537160068dc4837f00340df430f801a0c3a4d6c00d1359310e0068c428ae700342b9423d801a08f2388c00d0e2112160068484815300340544a2d801a28b25fbc00d17ed348e0068d22816700340595029801a50f2620c00d1881356e0068d5a9483003452041d3801a074a813c00d2b6511ee006847aa03b0034b6c5013801a572a3cfc00d0f3d403600695a8964f00345934ff5801a5d32096c00d02591ee600687b89073003441c4ff3801a52427f2c00d29e104d600681349fab00349d94097801a025a27cc00d09f13f4600697069a8f00346a34fcb801a5c227dbc00d26d53ece00696b09e5f00347974faf801a593a7bdc00d1ef53e9e00693128c77003431d4cbd801a32f206fc00d01bd3e9600691fc99ff003467f4f95801a4a927c8c00d22593a9e0068ea69bf700346fd4ce9801a33a2322c00d0c89309e978842d2b9d131e2b592588987003415091fc897b12f426184c7184e13646124db188aa36c27c7d1b51ef30034a6290f89cf3003473c4ec1880e3b023c1c1e10f050e0e0f282bb0bd6035c1c18e709eef00540a596589ee722d494e4f6d9e064872715c2b91c550ef600683bc9ecb004c0118cfa9a67004c6994f5f8a82421a7acc32526693d3e00486051faa54e47a3c15b04d13cd62cf85e10a653ac641e877510761f14758928a9e5709ec16186d72b8e54e40658cfa8c07003407382a5043a48742ff860305864e4492c8737051a555406590cf229e57c278fc21f20a93c0633597009ddf1af42d093fe9ddb1ae466d4d3380465842178c1db0d8a52b426f8cf923ba0bc46994cfb99f6443a771c55323a53b5e04687589da7566c2064ecb8e420c940f0834e9d830cbcb964eb1a71e4a02471c3f711c53a46b3288b49d1707141fd84b89af300342a8862711322d442e08d792251372e2968a9705dd36c62298f449b4b0e949f14d558aa657d26a7c5c3080e411c6a88cac918f) (ReplayFast.packedGroup 6 0xc0c61284ef09da0c0c600814319620f8c1ca84ef09da13cc1818c1907ee13c461a8cb10076370c23096a3072631ec0d843958606139c22943038946119c0a18cb1007613c427683e5018a0e5430480091256118c18189b6872b1034658814307ca00ec22683c30729128e2338143196200ec37a84f309e213b455d8aab11ae0f94251895100122b244ed8aa306d22acc23092bf152249ec56586672d46365c71483f72b99128e07b84171962050c1f284ed11ae13cc55584f11576119c01d83039b9e17e42aa86290c4e177c18144679962128c0a1446389e613b455580c5134d06c60a181b11961114e0a18cb107b20f8c6d4444d8286287c658433d82021bec19e43a385ce00ea06fca1d195e141c28280df1e5d0e5644c8dce83630f946e74143828635f40d88cb1007615641b9846b26da32146e18dc907ba0e9c6d1838b1b250e4e27784ed188e2b0c06289bd00125a546224143807635f42ac814307260dcc1468e230ae219948e143938c4e5aaa0a1c03b1afa15646588393028636bc31395eb16a21704bb996c6828700ec0c78142872700ec2388393031e0f7467243938076063c1c9844508ca0f746dc842510361ffc1ef85bd1bb20a1c6974393ad1200ea19ec6f9184d0b663138009001e09a213cc5510c565dcc20085aa836b0fdc03489a4836335f40d881b484af310cb5182d8836b32c401d8559031e0dcc88892dd002e06d467081971b8506d601d818f0ab213cc27784f109da2a6c5518a9f154206d41ca838b28f506c601d84711af900ae31c8123005506ae1d187a11add01762e09772807700ec65881ab009a59ac0d5804d06ea06ac02e825708be06c46e78dc307b6368c13c8d03190909e60d5838b1b26158402e8dcf09e60e3c1d3912310a601846a24257835647fc12b8dc92cc6375212bcc8b190906c60d591ff1b9106ae0d58d7d03620f846e141ab9afa06ac6ea8279190a00dc1c98ce104ae0cf48c38b551b6e1f7c24e912322ea016c1fb8d92867b0e941d48d93067a37221c9cc85006e01746e7844d074a0ea46c98dc90ade0f5c6d18d3107ee044c1c9444d80ba373c6ea91871b6e118c0068204884700dc0208c6a87272874b7d433d87ee15f450e840d0a0e037a13ccc8b0355095e02e8dcf040b0f5c6d141ab996200ee0d883e5036200ec1c98dc307ce06c20a1c3e71b51026e23395fa807735f419e82570362375401d8d9f084620843c983e71b5231dc66c8ccd1a0100ee6be833d04ae06c46ea838b028600ec102809b035613c4276844c835736dc246848b0356070c38184b518ee338204dc38b036a026a102c4f1231a4ae43b08dbd04f232020dad3070df6040204dc05d036202fc58e84f1080a101c04d89bb0bb626e204dc4f1018a2b042ed8abc807713cc27784f109da00ec61a8c17080a30dc2ed8c3880770e2c27984ef013600ec51c84ef0716026c203893d018a276201dcdb70c62108c4108793091a122c0dd86fb0d1a142c63b81ab1986335401d820526460ad46678233276233120d5c42310421e4c6668d0882871fcc3f787932236108c1f381431b72333463b8cdc8137323427784ed18022ef4b518c4714a61bcc6c9809b0fe61fbc3c9911b2646108c682409b863e06ac0da86e909e20ad404d90f126fa1ef2226cc3f1576176c0628c3b001226da19ec3df0361095e6ea844504ae0cf4b3896872bf635fa19ec1b11baa0cf422683939afa11fc1c9444d86ce1114274968507270f7c6d1433d867a0f946be433d888a1d846db42b589e613c41c94279a6fa363a12bcdd508a61114b3c95fb1af906c602e8dce82873404686847f1a0901766ea828b1a8a050c02e85c30716592c0098cd72db6005c91981b10aae4db412b8a1504f210149ca427989e213b44db80ff1909095e00493948363155c9b68c670716329c2e184f12bb6324c64b8ccd0f12448c9be8c75197101761458cb11b46050c6ea8d452466592c2ab936d07ba06c402e8c8108be32220d8c3dd2bb648cc22281b11b6e117c6e141b1814213cc27784231042206c3c987ff0b7a0f0428781b11986092c8b941b1999a0a1c6774143890a35a44ff8dc9056a28446a283d907c60a1c4ff8485089a174c6ea84f309da095c34d84f9028634046868cfd0b860fdc1e586bb182a138c60d41438d360f8c01e86ef03621ba44f681431de61e243c78517000e217c28886dd110e1f1419e82791a550ad64ff8a11090a11346a285d31baa06ac3748d831ac214f412b869b050e33dc68f803b13da050c04f87890f1e145c28a800710be09dc13c873f0a220ad406384e11a7527fe63a8d45142212146ea85c30b8a29246b08d771a3e16f44ff88049493170c5088a1f87b2368a50ace5f260d28461458cb089f30e8c89093a489470f8c6e14485974e073a181c4f90606128c8e0849f0af61212226c28b1baa11346be49ff8f2633dc4f6c54b049245ca226d6711962113422283d91b462b946db47a18f424e92454c72b1151275e1d193a4934b103465785051e5d0e362b7815b0c4e105c9a0963b04ca183c9a1405b89e613c402d83a5071925de1258202890b3234242491f90de46d248dd65f173a427a486c9a52135237e04f80a11fc123661908a36863300241908319142923160ad95c71f95219676a912f219d1f9e32282e88e6b147429685c51faa)))) (q (q (ReplayFast.packedGroup 6 0x128e01a8dfe890b409407f8ef685a3470c1464147874a051c85940f5815e03d2163c4e111a903d6256862b0b463dd404a859f2c7a098c3138599046600ecac880090c1202c489887b9079e10342d8850b10de20bc06681b9037a00bc96b920905521314754830903424e74a4e901d11aa151c2229045103a04741638d5f09c23a0a057c4ad2b2218ac2d18f750b3e1664004840d105e141c057821b1d52131424282d1016228743dc80f506165702168c263273a08cc31381a10a8e0254a4e85a30b3e58f425184ed058e0b42242d5e31a46138c48f42d18b4608cc08f887b157e18ec2228d4a858f05cc04190651b4a41b2057c62b095a168c7ba8009105e16641188e99058e167cb1e8627015e284c66342c7801220bcac885a30b3e58f4131859922ba45d489887b90a5a127415496ef147502be30484ad001220bc2cc8231051e08ccac88263273a189c0d08547012a52748b0878d0f5a0af431585a31eea167cb1e84a3010606a4057863b088a11846a5811f09d902be9ce949d2aa600240128609157e21ec27695e30a6e16c446a8655147e352a04ac2c72c1a02542d1859f2c7a189ca4a85a3015e284c3138095058e5834057821b02b25202163c0af012a167c313828d02960524716815927ce0ddc49040af858e583404a82630c4e08cc20f80af2cca1824ad081a1273a540c991878d0f5a0af4147937e815f233cb3280af03410b1e313859f04c6168cb1e80950b320b1c168821b051a4f9c1bb841e88df37aca278e7485a3189c04a828d0b46166400480250292052c315862317ba38b439a951e858f00240128485058e473c168898d02960b6cb30879929f2358c5ee42d19cb641b41d2837720c90b1e0048025093656442fc848500e64edc7b2912a815f0f94a814095801220bc004924d0b46167cb1e8263015602bc1548749012a126c16882eb015e189c055920904c608cc22291ff058e08cc23742c7816206849ce8bb90f121ebc16d84a320860b1c276d09907ae430a251cdbb1ce911be0ac936485a302bc2cf8627001200940588dcd015a02542d1963d0b320b44296864b166606ec31180ab0b3e166400480250c563eda168c2d1157102562d1859f2c7a098c04a81bd024e11bc05782a9090b0b6c8b8446f80124932093c009105d025602585a30b3e58f413185990012009423781c3038a049c056814d2d2e00b404a901288df012c00480251f4e11bc05580af1f22059c154446f9f4e3f24a1f802d2b8245c40958dfb01e615da234c2bb2941119e15b965c847f092c11f8f0a85ff0bfc184826688c70f741f38e7a88ab0cbc13344538aa210042d4444f842e08b2226c28f02a63c0a178c26904e2019c97e400d801a0bc20fbc00d03ed0156006805483eb00340fa444b801a1fd2179c00d05e5109600693c6884700349b14413801a4bba1eac00d258d0e8e006874a872b00343c041b7801a06da1c9c00d0e850dbe006877e85bf003442842b5801a213a11ec00d1095081631184128363154487a41ab916a05620a1d1f31a0d019603292de814f418c720406d92062fec6d88f3e80b74a6429a403b92362432015c009004a177c0078b58803f15448308536801b06c4015836f0286029c6e7800d00120f5c6d1882f0af900360538dcf00b6370c1b7802b007606ac006846100da0fdc102400d80b6370c01d836f005606ac006806d003e13aa036c36f005615bca0b969a803f016c6e1803b00561ab4036977306de15bc2a88407004a007a006c05b014e373c1eb800c80db016c6e1836f005600ecacc83fd00da1034b4d95750a0e18fc23093152add029e0158d790075016e15a836e8057016c6c9823d014e01dc01d81b1072635a468497571b6e051c67082df1aae0d549e0802a8727342401d863f014e06c401b823d00ee5d5c1c98dc91b860ea4230800d07ae373c2aa8d350d2a0d5494d87890aba4494a1185bd1a550e4e0d882b582860f541f08da31c66373a128c173023e112c9bd423d8362029c01d8dc91a1208f46db82b504a108f601d823d04a30b94670423d86ce47e42228455001a0f5c2428dce814f06c41288c8506de050c02281112c06097c68b8d451a1208f43fe80a686df016c6c942519ad232140d88dc91a12094411e94df100908f60a1805b1b2636b411e8da2836300ec6be855903610c0eb709404856b113cb3688848363050c89f8d7c835715442b785a480b706ac181805b0076372467089d70fe634243c982e51a9235a20d5c30300b606c40a18db71b92275c0d587ed088a11543ff800d047b0f5c2de8dcf051234aa02ed6cd1b56017202dc1430516016a02ece0d0aa258ec02e853680b7373c02d815b18ba050a02dc23d072635f42a283e1088a0ad40d8803b072a108c1b787df2246016c640846119110e5601d846f08d236e21c9c23d1afa0f5c1f081b11b6e00360a18dc3001a368a181c23d1af90ad611e8d7d074a321211ec03b0ab206c40a190f508ca36da0d8c14300764d546be81430362111422783bd19c106c60d88425005600ec67082df1aad06c640c87b100b60ad44eb8c851a2e28046e441439962050c1d1844d0606364c0d88ce1089e06ac6e483e518f6373a0d8c03b089a119c0d88507047a36da181c1b1089a0fdc06f8466847b127405a823c8363050c27784ed060630041b484ef09da) (q (ReplayFast.packedGroup 6 0x1ac403688a12ac90a0e022960284a320e414b41f78e061a142b941d38b3a001439480270d72052e7d2924681eb10b4273409580c6100a038cf1108b23e8a002c0050c4e01c4817902b07c20f9c80491ff1d8d01c6038809509c603d403880050c4e40bca4084051d8e0f7c3f58835203503d603880050b3e189c89f926f080a45d204ac0050b46189c2cc8233001200948c6926f290202bc6458d312b4218ec8104071800a167c2d1862704660024038913f24de10341fb8c5d1a6256848109365088a18ea038c0050b3e189c119902f1d8e3da4a4083df07ce4c8c1bb918d203640ac3c48f21088a11fc2358817204610a481840058b3e168c3138599001200942bf80050976025418b826101ea052c146807106fa21546ce8e2303a6139c8e0841f0a261ed41b3867107561fe4420887d23ca425439086a283a7189c07a828d012a098471180710b3e1014671801102bb444420f40ed85622e02038c15d01da0a3c31380f5051a025413083170b463dd42cf8599001200942bf832b1b3a388c20f87eb00264a44141862b2e1e3f54338848d029e070c03884b90562164c669919712aa26a45ef8c6c82bb189c07a828d000a27bc20f845f231903b631380f5051a025413080050b463dd42cf859900120094076840509ce4704711841f0806071428940ed8c4e03d41469131083e46341198627012a099407a828d2262107c3f580130012367407690f304c200142d18f750b3e1664012857f08be11ac0e981c32e4210e494884e70e5a5c3c182815d2c3e03fc4b7946b1301074e31380f5051a44c420f87eb002a004c00281f70012074c206949709c60644ae041f78012141c0f641d38c4e03d41469131012a098400285a31eea167c2cc8009004a35c429b82e303a6139c4708c7083a7002401285990b3e02541308d710a6e189c07a828d2262099407690f30b463dd411986090e5a578c7e887eb02ba587c07f82bd0f561e2c0ff8cca82bb3acc75d8efd1bd63ba42a3805907fd052e07a809504c2189c0a585a303a61cb4202809504c2001425d8f750b3e166400480250afe0564b908d7110aa44d46ce8537099e033c0e295e30c8a12e4b8c815d151a2a541b78393106e1dcc9ab899b132a45244c841d3812a098420692d502b1052e711828c81eb0254130828515f20024417859f227e03b400282e305aa05646ce80f519c64ddc0a3c40526a503d6313859f227e461405f80ed012a099418b80050976168c7ba859904664e740d0862b04021e3c42f949d028e411455f86ff0bae03d20a3c009004a11148698dc509d2578c8e088da81eb08043c487af0f2607c440e811d1abe18dc55f86d30c66482c901928b02aa03d40fb878481eb0d5c1ac908e81db0b8404a40af91c615f41fb8011003a05942068a1d0a0e074a04ac5a31eea18ac04a9061015d0256076862b012a168c7ba87e7015d02562cf913f0012025462e8026815f001407680f50b3e44fc2d18f750c4e166400480250a6e0a142e891c109ce101462e80af04cd03d6315859f227e168c7ba8c8b04ce03d41fd862704ce02c46a0970f0b3e1014004882f004a0a14154864309cd03b60a38627051a00142d18f750b3e1664004802509d60944315840d058e02540a58149004e388c0768092858f3f448274251801200942cc859f028e001427391c109d6168c7ba8e9f0fd60ddc235801505d218acb8782ff1f29051e313828d000a168c7ba859f0e5a051c27182511d3e1fac1bb92bd002a0ba47ca82ff145909463138405191d051e3138405051a44c48c6841e800b08cc31381471d3e47fc2cf83770fd600bc8c6844504a21664632800504c20f0c009860927b20b1c862931126fd0b1e16383e703fe151c77f878f0daa217c37f84ac87870b5482c8f431f42437c77e848921cd00161bb860905d252142d882d1058e00147a183e71d4100161e180051dca05cc1f39080858f3e841f38eb2800b07fc6a5879100161d940a08005058e3bf2168cf3f20fa3a0c86f8f9d2b7e05cc2a38ac684a3051c8c68e9f0b3e0ddc8ff86270b3208cc232866505c60b44128447582e641f21e1d1411bd50946254846f1e7a4f646648547218643141288f36828f051c171862705da00240a382610b4615fc19582e100da11f427680b126220cd41e182b1131224eca3543c3856226ca0a3c009098a051c7b884ec828f189c01d814709e2131401380950b463dd42cc8009004a18acb3280f5003e47cc1e184ef105e21bc1188ea908e913be2d1863a828f009c04a81470b3e189c2cc82330012009430484ef0a6e3cc484d8f87213e42842d8803f0daa23520a3c009028e02540138c5d0989051e004814708fa01b401285990b3e13bc29b84f90c4e00ec176840d07ee143c5108e831f3a4b24ac4450f8012317227cc6270012101407a802718ba2ec444444ef8b463dd431587e6828f189c2cc8009098a13bc278882f09f2051c296863d0c7e00ec8ae904123e612d411881c3290513e620280f4828f13c40a384f3a3e610320a3c009098a13bc4178599046205642768009004a16642cf8537098a189c277886f04c61034b3283c31d524e740d0949d08860f844c381471d0513c614284c489df1314013862700123dc401d44ed8c4e00ea262c62705d912b646a85170b621974a42905a885318c4214849509cd) (ReplayFast.packedGroup 6 0x94364818b0556009c0e585531ead062e00281370bf6474c771830706125c3c16592790316120e142955683170b2c2a88005026e105424882db23be292c6888002826f04dc0c584890d0e19ac615418b8906165c2ce8009004a17ecbc891c10d821ac4b9081370c4e049c0028729051a09cc2e691771482578c8db832d1b3a0b842548fd108ee101488884bb0a0e3adc2468d6d019e46240c5437f830e06dc3e5833e831712b40c58af306fd062e5368a73031629a21bfcb05036e0dfc3e580c5067e256a256c9cb126227dc88389e68953120c2cb859d001200942fd979123825c843948a411da51236809822e826f120c2ce87290bf60024012848d2e425e442cb8005095237042e691772bc61aac8e08a2d2ca6189c09382e1026e08bc008901306f62c9c0f68507111104de04682ab038a04dc726918d00a112a6196848c814f023458880a6891b120c2cb800509121a1c615900d24122be416e83108913120c2ce8597000a17ec6e0900d241a09f4b3744838e5247dc2fd85df00120094394880f16b111ee4fb85db13e50596247848b02ca338a235c49f094e1c7c24541a39d52454498a949f249e068cb97445988be4ae2229cf811d5a0f747be442d824e296a02ed19500b90e362b7838d26de58ecbb9863d00b910a6a428b3284f3001413c43ff872634721fec6a71072007a01ec03d006e010c6f143c7a822088c48543c3864a50b21ddc323064a27da1d5d5e92ec10e661dd8a06872f0afc648437fa5660e521bec15703c20c6c33f92250faa1db4414848302f905ee390817a86af403c88e9006866f495ca2b896684eb55a467888bc845338148dc8e7c830b51a47904183800a09aa0bfc2290dc9014e16381130012056c13a8131060a31e445f810d248202fc0e980d90e0a032c064840d2aa218141fe8527066e0564aca8d6724ea135c39387f1107a1dd46c4945b030a05fc0c08183033e04e409e8fb31f9211eca7190cf00a64e748c49226866f036420683fd02b609d409881d301ee568419b42c783a6002416385fd07f20d06488841e853b279c18d8aea826303649ed800903a60b1c2fe83f91222107c0fc811302623ecc7d38fcb02be433a098c29d02b609d46ac823329a207e40e9856b0e1202b40658341046204c46ed84452e0207541cb41318e1207e414e80ad04ea00240ad8d590dfa032c1a08eed02610bfe0048a9306362772163c0d908190a7606c93db001216b42b58df703f2518493b860684eb036413a85fd081909d60ad80090e0a1bf422995450fba131a0e9c0d902b60024aa195d903a6291c3ee95d9081a17f417f41d382b60024aec95430dfa1c240e940d982b600240f582c703d6101c37e800901b209d4145829d2b220d5ca67879f0a150d5e0ad83059ab2099a14ec2750192032c08680d903d6101c2b5870902b6002418297012dae16b466d950b263a099c147821d053a34e41ac430584ea043420380d902b600246ac8e03117e31e4a6782a5051e0b8414ec1eb053a09747fa9218853b111477390d284eb03640f584070dfa1c240ad80092b8e533ca8581d39ab21ae206cc7050dfa1c2400484532a8a52e420381eb00121bf42858a470aa21c142298b5106ae04341be80cb003a03647a78cd081b3056c0049545148e1c1437e8453299215ac20381eb0a160c142a88b5106ae04341be805329ea219499280bf0976193c2f286070b6217241338bf705ba08240c080d902b2245c5198c7d13a50366293823302b65684a4e81a1208a4e74103811d244e151c10187890f1a001c3d7919103a6036415985dd0e3618dc36d888722d608f414e863504e9074e1bf836903a50df60048a4702b61c1437e8453299215ac2a88b510e120d6400a80231fe621fc2c743578ad6056c004835686b300248678357ab8e545c30342a5ac464c6c0b282a4860b1bf41ce83992aea0074230931521510b1eaa195d9058e1ac46ac42ff8ad61bf438495431dde4632163d615257a5c02154c839078e1cac206428383ca2792093c12700560014ada8331024d081e9ce803f2939049e154812700561ca4004802529365cdc2ce91ff0c46081c54b8dcb0f920a0c41c85cb07f6470c34391272ee10a0e201879d28e5081e0048025055200acb9b840d0c4647fc2ce949b058e0a0c80682792382103431191ff001220bc2748207104a009c0de82e5a24e48d2141c009004a00acb9b93430d0e0a0c8988c831ee2009a163c2a9058e47fc3e480090cd61ca435c920d105e1a1c7d742c7855200aca3b42a980563e24046832d024e002401285970b3a47fc31197910d62470416382e1050a13a46e0806d0d520aa2163c6b12f22023419682e1088a002401285970e521a547e8847922ee4e5c2e68dc105520564822939d293a3bd455f42a9ab425de214bc02b1f110a0e2ce802b050a14ba128c2251745074e84988751fbd049e004812718ba1ca412881d3000a188c170813483a71ca4004812703a61ad417280dc84a347fc23886b503a720bc0fb41278056526c0048127080a519a093c02b2936049c3948009004a2ebc2ca935d0b3a47fc14181350d625e4423e91c109cd04d6394802703a601cc3818134824f049c39481f704a21ad417180dc84a3049c39481f72b325c3c142825124da002401280050b2e167467182072382074c20a840509ca))) (q (ReplayFast.packedGroup 6 0x1bc0e581bb0386007c183812d0615007e00f83790aa244cc0928f2d00de072c0dd81c30ae205846fd822d05d6059c0af8233000a484c0b481b1022e12343548933027e3b942f98e5a82d338e47f58f611ffa00cc13681fe82c344cc0e5857103f2058403592490986180c8934161803e15442b8848d061205a200fc06f0376070c00f816702c20c2eb2181691f95007e0dd806f003e590c0e18fcb0aa2072c87f852d0ae207e492c848c803f15440e1857103f2057c00f830b226606ec0378a0102be1544092857103f20cf4b68832924ee49642ff85bf06b21aa47ff43298aa20cf437e91330ae207e419493fe867b15c4246432980de44cc2b885ff045a3ffc78081d4861718fc1db8461088614dc2e393bc803f15442b8801f0d5a1232172c06b2469007e185970f0ae207e400f85cd107215448e085c120c2057c037913303960b9487f828d219e0ca422284e901810ca60028551091a3ffc3358fb885cb07e42b8830b2e1e007c2e6806f03960b9212bc005246a44cc035412580de049491a913300d644cc0928571000616a2092c33d04c6049489993af0652420c72d906504ae41b41d2816902b10ca69d782630466049403781f9065200b4025913306f6396a194d3af067a098c092806f2266072c0dd837f0f2a0e241948e5b20ca41b41d281588653098c002806f037607e48f9832908210e26577849a86ff193c9d78263000a01bc89981cb037615c408b8ed906fe395447c83d92c76446472c80bb0a290dfe8998233275e0dee83291331db215c40fc83e307b20dec1d2907d20e602bc836437ba2663b641f283d907c6193c84091c720fa41cc2228ae52c610cf68998ffe8653433cae34309839606ec0e1801500460dec487907484af1544002806f0ae216949bb962522a213c20b4c5710aa200142d2806f039607e410d90ff061205a4278863f04ad0c262a884c30cc20b46226912684f30c9452241f787123d220e9c0431be90106020803f271503d606b837e81d3138c19e40898a4a1474246400181ea03a43158623000a022400085532222004c1b991ff00d60a34948939f1ba21b0c7bb40f581d2188c04480010aa6444400991ff04f201ac52840e985a203d4074872b0aa60dcc0449111002e4db48ff859b27fe14b40e9830903ee07ac90890ad118a063ca3141f78aa6444400b808901ea03a439583730b364ffc29681d3061200442088329241a1ae428a8dd103ee470c3ce82308653154c71f80f483a7154c888801703a63662184c0890aa64db413342d18112154c1b980f501d2444400b9461233652da074c0010aa647fc20b840d01d20b44a30870d27fa5502168c417081a014c07a80890002154c1b984452222005c9b6837723fe08cc2cd90ad051a4034184885d10560b448154309882e0a349b6931b081a08cc07b869506e61114888802f00220ddc22f8d97073e0ee48e18cb70c5e1254194865f08021104ac2830888834dcc2a387631e89100684193731efd0ca67d0865f21ce42047a1844121b10506390871b18ad03d60a080898002154c888801323fe002c246963d0a4a15ac04493c9247502262a9800b091a18ac20080050ada58f40009111002647fc16a828d25224bac199400b8002154c888801323fe0a3400597910c460cc4aec400b8e0a4a4409b960127910006674855300020dcc313805d2222005c2888e0d2bd65aac27c96c68003154c1b9862706ee000488880170a2200449b691ff0ade4ddc24685370d0a40ec395841726364bc424780f513bd00062a99111002e144470683730c4e0174222802f00224db41bb91ff001626bcaf58ce92d564d3c6d582332d8e1a5496684f926ee338c34291f32686105c07b931b060a4bc4247823101ea20ac17584531c3a0ca43e187650ea2000404444f989f20efa0a0c55326da586a005c00b0aa6444428883730c4e01748ff95eb19d25aac6d596c7028213e69a186871eed05069b69111002e0dcc20b90ad087220ac2738e828017154c88880170a2238341b9862700ba1114008936d23fe13e412589af2bd633a4b55934f1b565b1c2e082670a2a03dc856921d087208c434393431056139c23a8ac71a96152c00581411e0913e628784f88a23189c8ca44f98aa60dcc313805d088a4444008936d06ee13e4288944d0f221d944d795eb19d24d3cb6385c104ce245c5b680f70a2b105c20893430e5647cc34392fc8a23189c11982390e1a3ed2287c54b09f3189c02e903089e34edc261940488db26844d1899d08da2532277c44f0dc913b621390e889cb07c4019916f0f121e44398876500f6000226bce151d2a3eb4876903d1fd23f5c01a805905223d7a267c5d70f09131ea9d84c582be592225cd2751c6a5652254c28b215912462a78270891b16ac00285a4838b0f0c5cd418b8936099a079ce11225d01ae3158005011a062c31381c50316002424680f300d64ebc013448d800a04dc89a8ee3050a00148e986270012000c94e9669101507160049209051a06f40e58e808317062c1748005114e071409b8551000a296a0e2c18b0c4e001409b85fb0aa647fc77186c905de16ac14682ab25aa10040e2913105d233d40c784652de1062e00285fb031612247ca8015003a590c3f5802689130014453418b800a229c0c543099e223e6c3b38fa28317001409b85fb0012) (q (ReplayFast.packedGroup 6 0x45c2162cd9d033e0e24320422f8096011c0088013002e44ac170822f001a013c017813905b60b9c1c68233212205647dc8933264245c4526815705d641149ce9503157e18cc9e786550f12293c3d7868726860b1438d89bf23c617cc8fd438d9b3a249c979819f0c820db445a9597051a09cc17a838986f60dfc53b82bb128d0dfe26f92e286f7256c15d8b0886f31cacad3436d8a361494113930086d7003411782e1008e0b6c8b8818b124d0036170800d00050d2611982a2801b0044117801700263674895804b02720dac1a4800d057658ac1bc831b15260db45e3437993ba0db4530400d86923674aac8379126a2504497894509be0034306954e86f3367418d894b131e0db626f954f09324b8a1b5cb990576261214ec62505390cf62be8888845f0b840088017002644ac023804f004e0d9411782db05ce0cf4151964322065cdc1a1433da2e20cf43438c2a867b009c24d8003253a057c45a422f808e0b841b2804f004e005c2f0822f06d6296c19e822722c6520c0e58bf286d7005c2ef82e116b108be02382e106ca013c0138011002e004c89582a32c8608bc881857906860b9c35b434391060f241a14365800a09c21acd13111110cf69f681aa86531f3440a430ba76e06aa184c49109190a8ea7991128513249c13882670ae208c201ec4f1115100c601e8c5b1c2e00c4757426f8e5210142ca426da5b217f430091d680734aec01f803884af023444183171b1a46cc11ac6bb23525a2420688b51b6a1cac7534213898e20020fcc68717f907d627582ec839b34e43ca86d7022d06d6002853283631c6cb49836482e3161c276416b8e2e176caf641698de218520b0d03b0bc504ee1f08e46826b44c42e78d5a815f042c00140a59a9a33b43c440a1941e513204fc55109190256034809480c3189c4d7405f93420aec60640198d76056c16640038032396c001936d1ffe3dfc00c8e5b000641940308ed9292a54dc1ec90730b8606d4836868b00be182431394fb20fd018600c8c8b1cb5017e00c8e5b0006027c9b690650822017c94a83f720e60f641518ed880bf000c00c8e5b013e4db4832806121020db41b5841123de0e347e0906d00be15a47ff92d520923dfc052934f1f85027e00c8e5b0006027c9b69064813f000c0309081013e3b641ec939520e5027e1448f7f1ffe3f7463f81590f120a3c8f9800710ea3544839406186ce006472d85d31916525200cc0a100c2006483f80770006027c002842c813f000c03b801920fe0284057961b20ca42041eb9073013e41b42b7966504ce16a204fcf7f0142419405790810a9a01dc17a83a51b4a03dc04f40af85160182050c019000241fa04fc061003241fc1eb83e120e641f405892411a62350479697732bce420a030c01920fe02843138f7f00ee23a417a809f2b2e532400090650a9a3694030906c813f3b640578fdd013e01dc17a8fff1efe00c400c907f0ade15c437b8fc11f861432057c2870143006483f8001292901862b790651db254dc1ec80af20e50066030908100323f042bf80771efe5d5c28c80a120ca46bc1eb8134814301848408003227e3b641ef80a120e504d6836966520e501862e9857f00ee000c030913f1db209c409d4061a0ca3dfc00c8fc10a321e24891806120e6599483686970ca6459c1c740619efe14643c480070afe01dc00c8fc107b23b641448fff04e228347ee906d10ea289434b401980c204d484082090afe01dc137801902d10186839856302c23ffc0b490810a76018442c879304263dfa0b4cf7f00ee3ffc02c85410e7208d44748d3d20c905861d383a920da0e2c83241358afe01dc1eb9065000644fc09a413ba0fe006472d80032102444409d80131efe41cc6968cd70a3241b41f78d9a827741fc72d8f7f0a321e242a09757000642041ee907d240e3cb41ad803100320dcc6f2964713d2111435d908320f205c40b594651632047c6a6869903ea2bf209aced911d6396c83f8ed901430e2c380906c8033058409a801902d23b6472d907f074e41b41c5907306b602840d890830a7a073484095db24661d644748f7f1e5a111449884e502761d4a0e6d07f026a396c1d3906d071641cc0b4915e836304d40b48ed91cb641fc1d3906d071641cc0c783dd20f9058600081359cb6000c83283a507520584836907f0c4604d452d41699cb6000c0b4906507520584216907e82d3000c89f40198006006489f8ed88033396c000907f074e41b41c5907307be42041438fdd1efe000c88880111cb6000483f83a70a3241b43c4838b2b32001c839866f10ea4fb400c416180060e941d4906d2bea41fa092c125056629120afc00505c9049612e9530803f06ec00f81252266072c28081b102be058400f9133024a05a20d8c307003e049489982e882c301bc12b415f8d2a057c00f812500de44cc0e581bb03860ba4183812d288a4eec9cb862f0c9222a427581610d1e12d425e41619e5a13ac25a8161097a00fc7c04161896a12f47c093732111057e00f812500de44cc2b8815f259608ba0afc01f024a44cc0e581bb000a05840af821b05d204b40b4ccdb2775057e00f9133024a06ec0e1857102bd058600f8125226615c40b080010b42007c092806f2266072c0dd821b21fe1a0464e920d039905860dd81c302bf4b2c6fd401f803e19ac2a8833c803f) (ReplayFast.packedGroup 6 0x7845a38019167e136485293ef107a1dd458493d725ea476c6b585430881006653b8021165a159400c840702062c5c590842b29d21f6459a87cf01d215a2010c01909f2040a00cc0210e5600640674021967e00840018b3f004200640ca8b2c819f2cb40678b3f0042000c0cac7270aca0cb457b91cd14ed00862b283170041033e59680cf03d648442038b17011a2c8411a8369231a000c9fc81a31c2251f459a40198cd62c5c0ca8b3f0e56033c0d388a90d76101c90693f900023a9c00c41958aca0654010c021168d065618b8a7727de2d1a010c4fd032a11140018b0927ae29dc0c38d6b25ea150c26c88c3004215120cacb2d1612478c53b40cf811a0c5c2b281e1080e15ac5908b35019e065459640cf962e15940ab80d3164229dc09f81790ed21dac4138775019e06bc0cd80bf195915ae046840716421cac58b83170aca23c41528bc501be06545968833039e107c1de94b514ed06562b58a77032a2d1a2b5c1d114ee2d1c2b4c381167115660f0906718b106960d291448a9b03dc493871b01a65a422a3c6810c9915168ee916524090896008801b044a2ff229fc7e9181511a6234932a8a6b43ec5af82b1132514ce4c689cf198236020b6d54f11220a4c0b681b68a5f1b2c3668588887f0edc21f452b897a1aec0814527801234fa28ac325181906feae881be89eb17b427a4511801228141928b8e89f7150478444dd89c22eaa264c32502aa23d43e0878321e21ea46d944818e92003447644198636000a1d1ce0901fe3a92141c0df083d041e062932e81a74b8414180d30012041c26484e114e614444e58a6b03a2078427d81030cea0c946694107a5c20a0c069800914f627dc26581d7167a12040e881030cea0eec5538cd281a70a0c97080d314f613240838a7281a70a0c27084cb01a62cf2141c4dd14de138459840d3a5c2034c083c9cb020e0a0c18d81a714cd0a0e4a381e5092a14441418a77057648943ea876d0ede29aa141c4950a22251c2028a6b2e3a1d1c5364107892a14444a38103064a29acb8e851481a713844b680c525c225b40ec84950902137425d89f701a60e8c0c38b0c81a727dc4b680d7164a106406981a70205034e06980d7064a3b2c33a974f0faa1f641418cd3010603f441481071a524d2220cc9f711ce055c4b6840516362d1c3208d368747055c0ec81b707260e8c3ec877310523b2c0cc8103027219ac0d3847715f6106492f4517864a000a28ac1df02061454a218a77080a29b228ac71d0c12077c04184fb2279144653880e914e5120659e80e9166d06960d2922c834f1a1c335832d268505fe119817e820f20b43ae84810366069c083450f89c24abca05450d9c5e09641268e208a03220c199800289f300242b28a7729ce2d1a272c1e109b7138446344c7976a37b46308e8c85f304dc0ac41f383e60be225ed21f0005120e016821d221d10d621a84828973056c20b44b5874e4f92123c2470a7d128e0088cd085870b0c7b644378d0619f20f7c32103dd0db6295836c82831c940a04431806a25da021c043094500a60148430866b147c21b42d384ba0cd20fec1fd05a512660048faa892320fcb87448f856e59f2241c6af204d119e1598732847708ec7af423f847e3c521d0c72b0741085e314821688bb4184b3b4453926203144e5410382060fba226c5db09b6110e93e95ba820729e45a48443020627d2221c4e1001241c438d957b161510b653c8b49161610b45a286c503ba1002216ca791616061c5a4871900121a844b5440189aa5472081c3ef001225ac2338b4914f20024b8d85fb12d62c2c06294410d8a1dcc3bc87c50eb6187408143ef969229e40ed871b168a10b422189f507de1134159808d15ce515405f84e10bb61002226c6d92289110e5a2881f12d510b65a28b490bb610b2220c13d270910b653c8b49085a2d021f7cb45169229e41f78b4129a64714308842d9ea22c2a1f7cb4907de25ac20383ef12d62d142ed917f15ce039c270871b03c2023465680bf080348fc58543ef903e2d12068c78901a6034439843a593e627d42c389e8871f5174951438d8cc619a487f438980a610421b5d145255a24121acd5e52286567a1a4d7731ba25c3c34093ba868709ac0078737065600246eb40df87ee037c20642c7857a0a3c0ac42aba4ca05620e4c28f24690676567832513b9013e0628990805f0b84025802f001a013ca40416f85ca009a017c02f0a9e0034023804f009605bc1b293a882df018401741519c22220a017c04f008e0034af2802f008e5d5c027800d0026012c0a8827114d605bc8f0895c82df011c025931b05b64a74b5f91b282a35d5c71c8f6120061d3c3c4918b224634b466b8c691ff104c62e4979281870d64146400d85c2004400b80132256011c027804b005e04e4006800926360b6c17380c30466444c1a496bf0b59030e98d80090262056415592750392067c6b381d7030e0b1c2038cad09ba0da4067819d21421ddc3b98823072611741ae8631018640fc0b78e4a818705540a887970e76030c75742c7a45e565439384b88557099c138857104625afcb1d822f811248ea098d31b28aa08bc155826704e204c433781f48557039caff83432c860b1c15543438d760d0a117c0092d7e45c482885ad26063dcc001400d85c2011c027800d045e0dac98184150906))))) (q (q (q (ReplayFast.packedGroup 6 0x377c75040c787ce0f740638f98838f0bf47638f21032e031c0e341f5822a514465d808d02220b841438b0304f60c3c05d815b01664b6c004840d22fa12fc44481d525720efcb128476838f3dbc1ef8f66836300244ee84e114c1030e468821505d20c1c9dd40b385c606c406180b31786044474d81f48363071c061c2870aaa030c046815b011e002413481b10a4e19941618dd68363030c0048d3f011a0444061815b04d2088ca25828705ba0c0c2aa80910bde193c04780090cca14dcb3b85bf0772090c4fe83bf219a1bec0c692110976056c0468269050e0c0c0018287011a0244b2582330222056c1da832509520564ab681b0895303dcb2d960f11be031c254841c876b0a1c04680912c96174c119811102b603dc5b7965b2c1e237c06384b922fe2e145ba83b5172512e60048511183e312c7008c568953002419285870a2228f452a8e0114c11236004819d0b0e0acc544446189c2132c6278a5681872f0c335808d02b6023c088810f071a0b7413480c3051a4f9c444849309d5030e0ad808d04d20a1c181815b011a09a4047810f0012124c4ea840c816704445e18647018611840ad82e311a202342f786650cda1234292857b043e310c059448d82b6234404685ef011e14dc2468e61046112360ad88d1011a50e47cb84e721761032061cbc30222123420380c2891b056c171808d0bde0b9c5e1811111121034046808f012212341e292ed005912360888475996e0a32059c525011a044408a815b05c60a344688223016507760ee86ea87f34a5404a82cc8713188c1fc838888cf2a9415d894c8883025421cc2e308671544b0d440b8cd60ef204bc097146d0fa623a8e8285af298416b8a08836328dc0d88a2e872b14bcbb9438585c6000a1bfc1e503b6254a1b7c0411e1d0d0e99084e108d1052e2a8856f091a16a4311814b004d0a4e386823682df0024417816e84f31a1c431426d90c6082e00080268333003c17440f981f20662082ca450346082c08280188417082c13c8317156a068c4d88a452c560e54343826d29aa2f640c383431861082e0d189b1156a0764618837f0739068e10581a305260d2e19880028417068c149800306561a4c0d141ad865650420d1cc310e3629140f0829317ea09740cf801906a6021c3ea87d10eda1f143878c23034630bc8ea931902fa4efc5d981ad0412362c5ec82bf2675068e5fa8c310526067c9418c2903d6006452281e10e360d4c3ea876d0e1e308c3e8916b04ba1cac2038c132422082c0d18bb28527291419083252c560064617829306de30a2149cc310e36097452284ff108e1f6c55a8bd9228a0d2c44f818718460a4c8ad436f948a07845fa825d1d82308c2038157182603841c2881506de0dfc55a43d5801e0a321a5d0a527de20ec3e283172c5645c415f933d17b1041655a89b1018a0c844d882b703ca04143ad87d706950e7e0078002820b26c404082b702090e76062850e872b035406b82d3268a304a1bfc18717b109e613c8c2e868707943628ec507aa1f42136c929062e0c841928019185e50e4960949304fa479a11dc0df0341003e5d3800e839f087c96a416180b208ea04bc3611435003e33c800f039e5744888801100020d0a00bcf0d04a63c92007c00f072a19e400481cf2222005c1bf809724660024206800104da5aac1dc4097873a0e5433c8009039e444400b801106ee48cc1bf83671ca20a1c18b85d3082a35549f68d871b56178c9ca8161012e0e7c2e08713184e1b94aa8882b00320fc41f48fe31f9e3cfc7ce90e123b222f21f8c46715c50e761ca86790012073c888801106fe39440468de52c8e26bc96c8dab272a0e741cf931b1b2d0e7600483be872b19e400481cf222200441bf833329960e54b2391511b564e541cf83be872b00242d6808d01ee0e54bd6875901a50e5600481cf066619e4a65866f2222004416a8dab249e0e7a1bfc1eb06fe00240e792332c2a0ccc0468e51080e19e4888801319ae005c00a837728aa12a416a8dab232a0b8c98d843908664d443be437f801219e481486790012073c8888011011a3944a2a92331b5608b4203839d09c626bc25d83170ba619c4372801922d22c4cacf84670e4a0fc456d94b115c10d5e901840a869346849fd8d5a84cb162c5e04235a53a000a0d7d3ed2206126c26091508337001404a418bad1a062a02ec00500b9033e067879a812b02540ad8c5c812b066c25c815b082206bc0ad9159051a280496a92910ebe1f9491d94270112025439592df069106be0cd815b1402104496a828d22b2172491d419b8336153c5a8419b897201744d782650a9e3a7c0ad89111b564e5404493430c1e066c0de84030821066e9a1860f11521cacb0a8411012a100c012875f25be1c44274901d1d15065696a923a819f38941ab40218e522ca200ccb47003225a44f981df00422cb453b8b090e3604fc26f94e7030e1b141bf91db19f2040c1b582730ee60c5c9fc892723e61a1c59080d707a900860108019082d00860698a77168e00644b480c5019e2ce42718021032a0a1c764955f124d06565a380cf1672008400c8969168e2c2491c9106819f00644b48b47031215349ab87730f8a20c41c08b2123e609cc987402181d22cd400c896903b20a145848187288215343ba91f31642035c1ca815713e5006653b80210aca) (q (ReplayFast.packedGroup 6 0x304016800901e6043c2bf941b006e22b406480cb02a2056c45a815923660944109415b82a2030401b8009115a03cc087857f28361cac08681eb005a0f240ac91a927a61aec6898437243a102c620827d20a90546060803701e6043c2bf941b1b6a101c01680091c22564498186e502b2006412b861127ed00de079810f0afe506c34a80c1080e00b407b81511c723fdc01b82472b223ec201bc02d080e0304079810f0afe05447fc90050a7638e434a80f71fee00dc457885682a30544acf8d13236505466da872b025f46a4753410f81e6043c0978151084e40e20a8c12f01e6043c0608407005a00040a581512b4200b420380c101e600040a58009117e036439591b31ba248348a9821282a340147fd83d71fed04be079810f0182101c016800902220364000814b025e0fe41208158825f00b420380c101e600040a580d901960324004812f02b246cc12893c882975a6c0a588a8825f002406080cb019203cc09781f90d0e501c386412f80020024060802d11ce045418c82550492176c7104115a0ba0062088c42721c5043e39580c1080e00b400492410162318c1e783cd021e20e46e8851d28c2074434290f511c604440ac8257079104462b391b3200503ce0608407005a00242d680c9019604441e7851d2222045409780f3253a400a097c02d080e030400485ad0222043c06580c9079e14748888115025e000c00493050bb638aa097d0392116056408fc2451105045606580c9080e04441e7851d2222043c00480c10b5a00b408a811f025e03cc94e9004825f056415c85870205047e00480c10b5a22bc00c41158182002408785ad080e00b408a81590c2200642c6904c822b0f3c28e911101e608d2088c009018216b40889355115e006429585db154e109a088c009018216b4203802d0626000a059c2590165043e2039241289103ce45a81512b7103060168cbf005a09c4065810d03d600240878571018203cc66d809f022103ce06c810f018200b4a6480cb021a07acb0a88fb01e604441ca84e8821f00b413340f38a0a0364016812f299204340f584070ae203cc86788cd1fea3f4404f85511cc2043c11840f389c607ac80940c1880e00b4133959104e20a2c06c812f2992032c064810d03d60ef4466912b090603cc7d3806f023e07ac203802d2c2a4d4408a82c9018200240858a1307320accad0411f89c6404a08ac3bd03d600b40049615087211ca088c1fd05d1043e708886481d715c417285a6818709c408140b78a7a4dc4b6e40b38c220062057c6a70cc6130c18882d0814316cc1f54091805e50fa047c187073900e62708442805b02cc0ad802d25b60232016c03901422c0c059815b011a0444016828d037e02dc119808f05b60c0c291408f811a00b40508b03022a043c0888091011e02cc01c815b051a06fc0048dab015e5584ab48d27030902de059808d0122043c08a80c6815f0a34118828f23e6103405780c304b902be05b9568814300b408883d51e8e023201cc02d016602340478111021e04540ad8009051a36ac007919504d2028401c80eb289602bc00140eb8166174c075800917ca297c62b84e5159d03aea9682b303c22e4c54484db16c102be004810b0462412c0d481990272273c0e281d702d65432050c15b011a0444016828d001e0564a258a13000500e60ad808d022200b4146800f04d20024b669195016606fc6d5808f0122043c0508587015e07541188039048643340c6972301d6101c1dc888d0e5e463a075c0b30222056c90b80032cb61a6c86583d9214100e6046808f00120444016828d1b56056c00782690142161c05782312d9a465405981bf0122043c08a80770b8638dc89d90cd029e41d469381670332053401c840713c2138c001869b214e23f40d840af82b60234088802d051a003c004944b015d02860468111001200b414691950166056c0df800f0122043c08a80a1289647cc825840d0332053420e80b781d603a468340a182b60234088802d051a02cc0df841d011a023c0048111005a0a346d5815b001e09a411896cd232a02cc0df8091021e04542e18e371a4e44ec0cc917120ea053401c840713c2138cb2d909d07c6437201cc40d078a1f8a016c1fb016602340478091021e045401685310176388c0e68b0305d100b601684bb02b6023405992db02220a1c13980910466045403b800901ee02dc88892b908b231dc29c851d088a12fc60e84ab0072332430881f104021e3c3c6878b0f26217c3d691171d6a0b1c1478e79029e028462b91830cb5028600488fd0b0229844648651099d00e601c8f4321b23e84a3280a1023e353410084bd0d321e2416a94e50f5e3efc82c40c7888a030e0a695ac816f0a1c2ec402d811a02cc088828703f6023c048810f022a02dc01681cd025a21fc174847716060dd47118888816f056c04680b325b6044414380bb016e09ec0e380c32ac20bf4569840724221c4c37c84b72a9a0d4400187d908c2204c5578ac522aa2a22061c15b011a071c13d8115061e02ec011809d01664b6c088828703f6023c048823301ee056444491112572000c28f8445018612cc6518461091a031c77d41c784f602dc05d809d011a04441438091046603dc16a82e103ea484437c84b7038e222488892b90a721114bd4800901ee085427084cb170d08560638eb31da2) (ReplayFast.packedGroup 6 0x40ba063c1e31c5650bc2ed8eaa8173034ca2940a9803e003c000802d01720b8405440b985c6007a05acd251cd102ce2869328803f00b4000827101ee5d5c00f86bb01a6063c23896891d063e7486e8f3f088a15041f48ac6803f007c222802d000209c4bab800301a6002400c8001005a03dc94e80db1d0a43747cf818f18ee43947a0854b0ec5007e01680012eae09c408180090032000cb449233097a176c1dd401b803e101c016801b2262353c146401b83d6032400f80b3003600b405a90ad00021cac06380b9083e13dc5fb40c9803e00b420380b5000232b40449047017300241a040b5805a02cc00d8270816702d40648009017200b4203801b0b5a00040a580b3135e239c0d081150bb60c62064c009017216b420381eb003e000439580d91ba216b4b0a89af28dd02e605a80b30036031c203802d0012032c06497570a025b1498280d30206384406d90dd1f3e14140c78c7701723b747a090d7064a21ea065c0b50166006c203802d0196047a06dc5870b16040a065c0b30036101c016872b1b6a04bc45a40c980361cacaeb86ba8167031c00d801f005a02cc05a80c904e20324004805d225203240f593430d0e42b45fb40c980124a748d989af1a2502d600d8002816702cc064802d080e007c0638159016a0224656904712410326059801b005a09c411a40b5803600b400082710166006c11a40b38d2a031c0ac801b003e101c0168cad01ca0e8405995e11ec238e47fc80012ae102ce00f8407005a32b4072931b0e56031c0ac801b163a248400095d723da09c440091b2803700b465f81eb0166585400480b518f2006c342840702ca0364bc8846b117e0b8c06481eb003e46fc016805109d24404a9e40b5816602d400d40c98002063cb3940b585c659ca00dc1eb0166585400780c7003e002405a801b01b25184bc88f53004648ea00dc40703d602cc3959615016a032400480c7017200b445a801a81933a9c34e81331ea5006e0048407018e02cc39581eb2c2a02d405c8f79001e007c0ac80c903a2006c20f40c9803e10ec49040b988be317c7c740b78172038a05ac1eb016658543958695001e031c00f8407005a002407b80c9088a074406d801b019602d40c786b5189a08ac05b80f30dca58ba079c0c7005a002470a8aec816f3b74718972b1e9a12ac31880b71991032e00f81eb080e00b4856869c816b101c0f580b30e56585406481d10196006e6578a1d079a53f405a95c10036008c24840e3884e3c1a06dc0b301920744203800928c200041e580cb801e007c20f40c983d602ccb0a872b001e0c5c00f8407005a0024064819f0346032c06d80d9000251bcbc840db81b622d43b08e3081b73a9c34e84a709d1032e5158beb03c21c1c5fc40c983d6007c01680c901c6045a064c00f003e101c00480c928c200047aa40c98166003c00f8407019231cc7f2841e819302cc3958695018e007c203802d01ee5a24afd83731aca1d841ba929721e614e4008844f0dca39f486b8857216102ce17082e30165031e00f81eb005a571a060c1e10e0d02ce0168037801e036a00fc1eb01664d5400f82410dfa574c0ad401f816644fc28d80c1006e4d54079801f001e101c016800902b2031c3959673252e37dc75386e5003238ac2ed9418818f030400f800902b2101c059913f0a3a457401b935501e6003c01680db18ee1d6400c80d302e2040a059c02d01663eccb1080c7003e032c06480b31f66101c88f80f3005a48740d540c78182007c0658009115a00dc06480b31f665d243958407223e03cc00781eb005a1c1421a86e50032043493280c7055504360598fb30182007c07980cb001222b401b80c92e921c2400793990e16198c9d040b3806e0b84079810d03d602cc0b5818102a21cacb398fd11fea2cba0c0c2e3006d05ae01b82e302b71bf438480f30d6a054601b800f018200b406d40b3806e02cc29682e30012007c060819f01e600dc007810d03d600b48698ee72ce6036a059c40722ba0544004801f0182067c0798037001e04340f5802d016621fc85484a1007502ceb5b82290166109a0a8c0f3006e003c2ad80f30012030400f88ad006e003c01694a301b503ce060801f019200244568037021a07ac203802d01b20b8c20785ad0002142cbc886ab02a20a940798fb3094e32f4170841a81e7000406c80c1003e00dc004972102b2359c93a80f3088a0ef4a5a40f38012030401b80d90b5a5e4400f946118f2067c0e886ce818f0454715401f806e003c18b80c1021a07ac203802d001203dc07980d905c651842d6800122ba5e4435580c90196031c8c281512b42056c7d9801f1c263ed439e8f6f2b623d8a0adc02d0012030407985ad117e101c0f5803701b2103cbc886ab0192032c0a882a50002568408682e3018e1a5428584a705c22ac446541518e3e5a6c1d78164821f176c22140f381e600b43ac40f3805a03ccacf8037001e0304004962f205d03ce01b83170182101c00495910dca006408789cb13d603cc305410f880e032c064911f1f66060406080092b221b9400c8037062e02fc0f0922501e629b42878b2481e71f5c4338407018200dc00795910dca032c064911f005a002400c902f01e617acabb81030e56043caf2913f2ed62f32087c407018200dc00795910dca00b4817835901e70024b1740378516))) (q (ReplayFast.packedGroup 6 0x1401280d90e4609c4134806701c74b7c10f80ca81b300140ac943905f2000c4a181e901b255fc447890681b32f4c18e8b94819718a48b18cff0fcd02f600785df0bc22cccab98f56817328cc15d89388123024403780b5049656b205ac9b51cc50246037807127be0934ad6407189120252037c0711f0d014e0078e6c807301b40cf403781be22d2016ce43027638ea00fc69b0205006e00d9551005a00dc0298039003e0304048402d803e00e401b802d016a27da016c01f00a600dc0168cbf04e215fc10c80b91726298c828950d00dd02e60168cbf04e215fc00f801b2aa200dc004947105ae414445d806e812302e40488be928e2289a05cc9e7016b51c4216409181222a6499984d9038a47148289526812351c44e8933309b20f0c8e29051056627ea00fc01b2aa2014c01b802d016a02e499984d9062e471415986eb003e02f413380cb13f60c6c5a5401f806e02d405c84d9238a006caa886eb00a60acc0a99333062e00e400f802d15ae0a743438090817302d400d9551006e014c01c80b914d2030636284008173014c01b802d066258cc05e82670afe032c10c8a7d2d66273205ac053007200dc01680b514f60cc4b1982670afe032c10c8a8a816b014c01b802d016a0c5c0609633017a099c2bf8219019602e450440c1816a0c5c01b80530072007c00d802d13ee23cc4738b0d0d0e478c598866b2e6638ac11284c52906102415f82cb05b6535c867805104e649e468d828c816b53b401b4053807200dc00d80090032554402980bd018202d453096b3178d030617f9332816b002499984d90dd62e62029c01b2aa20024999819d00a6223c0048a2328e22f92029c00914c251c462b4039807200b417a4039862e4ccc01bc053006e006c01c8b43016a038c00d8a5d25aa302c10481ee816b006c0298039168600dc52e955106420ae45c68265181500e602980370036002401c80e5016a39a41f840b58182039400d8053007229d401b9711160e4bdc13991f301690306029801b007229d4072940b0fa21f143ec80372aa20acc060800f160e4a04139828d017e4cba060c05300360024aca877b13e229d406c955101ce2bd40aa9711160e061c48281b704ba187433580c081cf014c00d80092b2a23bc53a80d9005a1a1c11284c508125c441cb8b0681cb014c00d803911de036400f802d00120c5c1d5868701ca5654048c225098a228c20482270596433c0488013050249e492c80c081cb014c00d8317007229d406c80372aa200248a287d710ce39a400d84430c2e21a49174039806e006caa882b901ca039c190803913b5039e15c801b005a186473285e50bda162c5b5866f0a1903962ed803681c7006c20640d9806e014c06c801b0e82002407182b914ea0fbca0587d50fae21e44338b1501b65c342ed816881c7006c3a095510012038c48a80db2b1d038e00d95510e8255ac37685e50bda038c5c5921d17c609cc97b8aca81c7006c3a08ecf2c4e2c5206cc01b0e822d0c5668c5505723b3c3054053806e006caa8802d0012039452e80d9171a32ac2f6805301c6315413883251181036601680d881cb00dc01680e501e6036607380d9071a0c14065c21d019503ce00d89db2aa200b40048a852a0e17b40798acb2c6602f42bf8a9106362452079c01b13b60c9410840e5805a014c06c80e304e2099c2b880e5046203cc01182cb01ee233404f82e881ef00b413882670ae20c2411740f3806e014c06c80e301ca00b413382710ae253248678309051a4f9c00d9551003e027c38b85db09c2248469d8b5c81cb006c01682670442360400140e3805a32fa06cc01b005a41446c08cbf00df00b41b14053805a0cc4b1994c904ce02f402981c30376072c0378fcb1f0a34e4096838d05d1014e016963300a60cc413394c90b36168400d80cb00220074072821d00e6036424c8fb30226014c00f801b005a00246a38edb23821294bb98c6515fe053452192f9122d0366016833104ce032c039821d2c66014c2d0801b001203641469395077d0366029801b00124f9c1df40cb817a00b4b1980530662099ca64859b0b4208c407390ff071a1a040658015059e0ba40a4920d1249032e00f802d19f6433c0178050817b00b41988267299258cc2d0801f003600243438221017900de00f801b005a00244958a59006e032c138826701b20c94ab18c510d0e08842d080bd898a102410782cb219e42b4048827f055202f206cc01b0006032e0048a5906620cac628926b177d00de00d800918a62b2452c955100320c84a0587d10f8a00dcace801b00122b245f0928104e613ca01bc00900362b246298a5900320c84a0587d10f8a1f543b68c07006e021c3878c3b0f062efc19691712f0e2f8201bc01b0012296400c8c07010e0c8456481d7005a31442d69655068e05ec72e864f027200da064c3311b1902f69a380bc81232e8c04880508183014c91540b986362d5a05ac0d31a4a27c40608b1e81530f7c73b401f81525cc401680010eb2000400f80a9016a4a5c0168d590d2a003c18b801b081a002400c90ad01725a0c27584e718ee111422f84950a260b541fb81851c623b749c48b692931031e6108ad0816b02a400f832d005a35640078317003610340008367227e146c28e802d0eb2002400c8113017e006c05c84bb06924b5400c80c7016a) (q (ReplayFast.packedGroup 6 0x28d202dc05b0036025a08bc32123e9025e39480090132005435e8c2b0b2e01ac17394bd122e0afc04b4115802a006c08189a11822472444e8bee80b700243438234809f005400d8727009e1e9c27e80092e7e274c1909282809f268c0048b1b03ca005451b88d901021b841a981b324c10026004804f1346016c0628aa880b700a408a8c1100b6005400489a303ca31643ec875d000a4d2cafb914716e2395c29f8a36809f00a4002934b2bee045c72b8405009e1c6c08a805b001200541a687d122d6046c146894d15022a6c1398298823700a40028117269657dc72b804f0e36002405f894d22f22a0208bc04f002a5a2a027c015228a1f443e280290012045c05f828d04e64a040274117802a45143ec871b09c21374abd8990822b1ca400283310d7a0014089c0292695043600d84168213076c64381a507be19ea07bcc0f1466005455281e10e360d443ec801b09ba267a04bc09713a503d696a840c81bb50ec0cb93dc8043002404c80051b22034401482ed0042002404c80050052317406889012bc2037c94a8014804303740048099000a00a42ca871318ba008403b8533001200a404c8005269603745d792c301a20dc2010c48901ba00a401040dd81ba000400480d081bb1cb40148003237600149a5862d01ba4dbc7ba957d00b503ce014828c80af015c08d873081c7117c9c940d9818a49a2065c015134626441b0894c817b1b1468c40b9800a47da02dc01500b65574a8a405b80121344509929d00b653340028317080a300c2f89437041209c403b88a480b70014a1c402b802a5cfa014c00f00b600a405c879d0c4e002401580bd011a000c11a880b091e567a05ec0b9005618a4007805b0bf200a420181cb0c4e002401280bd297e09c400195d101e6284a05cc05b01c6574401486270196170c0078009004a2d641cf80d90bf202e416c40f3a02e596a065c05b01c6170c0078009004a2d641cf80d90bf20b6403392df0196088c50940e3801e0d9406cd1bb001e03640138627005222d4bab805b002a003c2e18009004a2d6420286290c4e17e42e9895d16362c5408181e709aa5584327845d08421b0410b40d98b86016c31486270bf200a40048025001e155c69e964b2eae004c06980d916b227e41e88103000657e40c7849d1a82114c32f96ad01060c9a02fc61b21460ea4652405b80b6017c0078365002a177c004802516b2522a06cc0150bc2003c1bb862706ca245cbab89e880bf016c2ef802900120094007836500be34f43138b5913f25d5c081851708a5017e02d802911c9016e31395d10052182400791bb0466036400a802b00be3fdc8018f611ff2016c1aa405f801e46ec06c805f0c4e09a4314862100ee177c2f080090ba6082401280e3291e125cb5682232381038e07180d501ae2d92071c01503ca04243ab875b22d61f5c7628b7105362fc206cc6272ba200a400792952376003c2ef8009004a2d64310862704d200a4ae880b98172596c03392df0196088c80b40b98c4e003c0048d9080bf189c007826900ce1884004802501c500a6313802900be003c053c49b04d1017e04680290c5218843138009004a003c2e985e10bbe0a1c9238b591c1e009c8888011135a0e6c36084051e96000a014c0290c4e0b6405c9151014d00a604686290c420024012800f0bc2177c72f81af2822009c91995db00be00a47ca40b9890e189c2bd800f0bc2029c2ef8428814f003c344826880bf003c17480a7017257443138009004a193c1b3800f0ba6017cbab85df16b2034c08186df1122224c40487db07da3b2c22940d19af64fd205cc0a70012379469e800f0c4e574402f975712da27dc06983e91d45029e9198465088a006c6f2800f000257acae884110b8a017cbab91f301a6249c81290331ed63fc479183e9024613ea02fc00f00ba09c2011c1870a1d005600d80d100be03640ac8137002a0c5c05c401581a2017c06c8159026e0ccc00785fb0e5a1c8c202800105c60bbc04496452ca20b8475480a7002a008c066841e814f1c4472280a6817302e4b4140e592ba0c8449c40d180be056409b805f01b208d205cc2b708d9017e012815925e603dc0f282bb181e017c06887c50fa2465c079827d022a02e2068c15925e603dc15d80d100be039414280f3a5825002072c0f701ca0aec60786c502b203cc19f827323e62fb406b815925e6017c07b80e50576303c36280f303ca1c6c1a787d9017206dc19f815504e64b045d240f381ee0aec07281871549017e07b82bb25e60cac19880b9174a49ac02f40d181ee0aec607871b01ca079423380d1062e003c1468113069d034607b82bb02b24bcc0f280e5181e1b1423380f301ea2e9408681870e36247448c8233017250040aa834f1d9a3ab420987d9023a4d6409e80d1036d03d610d934525820c345f68273029e03d208ad4010a2a50e4a4991e6821b031407bc99108ce03dc4cf810d017e4cbc4d1410d9346119c05c899f0e4a03dc362810d24c64ee427088c7140619ac192805e822709cc8cc410d8d8a119c0c380b9133e1c9407b92f30ba61834146888f04e6267494087cb0f8a1f1c3bd87d1056a24142158671277252e402f40f783c202e2079c2bf030e543c99d40e585762f4206cc0d9062e003c19881b501c9039e0c381b681cb056420691f304e60eb206cc1590bf6) (ReplayFast.packedGroup 6 0xb404682e1050a07ec02088b5042e0bfc02696e924da44fc0558edd088a117c28d853902224ed40f894191c6218441ae86310032049c9048103045a1604047803f014a4582020c28505c2023400b841527da0104047ce051e223c6478b8f41006a0a440b0404180da0a1420a93ed001e005c76b802d011a07ec0208217009a5ba49368c6f08be044404784d71fce3e847e991d92191023e8a886110032049c1994041882a4fb47c680412c12571410180df0f1244346fe81110752226c7e2406d802a005e00b806d05c2023c059808d2bc9023e0078f6900da32a400b802d05c20a1402696e9011e0344936845f1e4245843c490311f6a40bc7ec902d0382408a068c41527d9023e036808d2b3e005c18b817114d62c6c57e81e5011d01b68ff806c81670b8c81040179ed200b404682e1050a079c0fd82e300da0bfc07180b31bf208fc068801681c7326c72480d181c60342059c0ab199a1e243d780b301c64624068c553009a48d409096431d32160c45887050a8e472a059c6e502fe0bac17d835680db0b84046802d05c6003cbbc926f01be5682016c08d05c20a140fd806d01a200b410b8f6905c6003c0e482530472088c0598f268447000421341c99c7a391a059d03d1fb602cc80f8fbb03922112016c00f044612bc6df82e3024200b2111d02b001e0f8481740d181a640ac036c08d05c20a1400780d105c601b410b82ff0156088c8ff84ed0b72006490490c51fc63a0c79f8f9d21c247643298fcf27da42d2111d1ff196901b617180d1011a0b84ad2847d00da29bc0b281d9062e2c040478b3081bb3a0c86e80150752426a068c2e301a60234142800f05c2034410b91ff0166109c1ed8259049a3862068c0d3012211f40cf8ad10446482439695de819f0c5c8774055823647cc108402d819e00b402a903d201e40d47938f6f01a6579c059857d2031015679480d100aa3c8c1f08f1c81a340441f0903680ab03448058ff100aa0d142be8fbc81a3034c1f08895095e3fb4b2182eb01b9006e00d80d0860f006c1bf420580360812182c01b0a690bfe00d95a285fb006c1a142f98036114a178c01b27e90b9600d837a858b006c162426f803609ba144c01b051100960128cb285b3006c25642d7804a0ff2168c01b066d019600d8064859f009482a42cb8036367203ac01b00e90b2600d855e858f006c87b42c3803611a215ac01b0c810ace00d92de8557006c6c842a980361afa152c01b06290a7600d8e668537006c3af429980364c82140c01b202d09fe00d953e84f30094a5142658036538212ec0252255095e00d8ad484ab006c69842478036599a122c01b1015090e012976e84830094ba24235804a5872117c01b129d08ae01292588453009493b422780362712112c01b2091088e00d8fcc8443006c4894219804a479a10bc01b19e50856012919a8427006c75e42118036249a107c01b1315080600d8fb883fb006c4c641fb803620ba0fcc01b126507d600d89be83df009498e41ed8036293a0f5c01b22b1079e00d886e819b006c06641e3803607b20eec01b1281075e00d897083a3006c45541cf803622e20e6c01b116d024e00d80928397006c4b141c78036255a0dfc01b12b106f600d89468377006c4c941b98036256a0dbc01b126d06c60128536835f006c4bd41ab803625220d2c01b12dd068e00d8982833b006c4be419b8036257a0ccc01b1355063600d8974830b006c4a24181803627020bdc01b134505c600d895c82d7006c4b94169803626da0b2c01b12c1056e00d896682b3006c4984153803625e20a8c01b1301052e00d893e827b006c4b6413b8036263a099c01b139104be00d8952825b006c49741238036271a08fc01b12fd045e00d89c2822b006c4b24101803611a41a19321137e077429a40258036009206ec6331116480a065c32502050266171801b0196040400180210022026406e944b131a0aec08540dd8036234403392df1b22034400a80210132293c499831f131611a493380a701ba596a080c021012a006c0688101004204542aa93950ce5045600d80d111a50406010801b012a3642008c01b0132066c3358011236e4f4a008c011008f00a43914011822a004400d80990e561d7c8ac811b008e585408b81011606124c6da8d74822f0fec6a084911ba23dec09a912705e1011e08d811500920114023801100361d7c8ac8099037a141c08b867311a648044ea41178a0e06ec0dc872b022e0fdc6c38889001e1af208bc0252c460edc08b83311b8e073c76193c48237006c20841179f7211a4499813f2179045600d80990336006c0498067013204068db826881cb00a49ae40a7ad1a029a065c021012902be0658571015d036600480f6819709e43684097805257dc277405b80522ca2027c009002a006c027805b062e367404b8b15133a28c404080e50eb61f5c1a9832d1811025e00d8d9d00b60c5c0048015080a032c06c875b0fae316404b40d9802a006c06c8ba1220a2a6a06cc01501b239ba065c01b00b62534396801505d6268c2708109065a266c4a68015134645143ea882912722684a7389970202266499885210195025e196809681cb00547378aa281b3005406c8a2901022c3a02dc05b00121a5411a405b8012006c02d80e50005025e004929d0229016e00480150036026402d8103022e)))) (q (q (ReplayFast.packedGroup 6 0x75c0a8832328161f643e988430f9e218405e82d30086011485282d0808b1014074818d070206ba021d40b0fb2210c3e881db00160544390802902a619d421185e5214a0674391857f19a500ee36287c5047a0a54940403994ca0ac40de403195d20ac409e401395ae0ac40dc400da7aa072a005c013042200341718013056a010c009800b006200e425d8045001a003c19691b7051a156c165804104fa09e488186e5003200ec17286eb0045010e022803100160034007801300ae0154222828d01220884139804280af003c098828c80ab0034009800b006200e40cf847900aa0164022800f00ae0a3202cc49f09c60814bc840578026003413d800b006200e40cf847900aa011400783d3083d0156359860523e65e447e8827d0fed00e623e8038808b001c006403185c20032005c00d065a003400580308087010c00c4031801a0234018875900260ad434a8019011a003ca1093890bb642e4b5490e2807f0aec0e54031a2064b54009811a801b0154018800d0cc619a416e9267055e0db440888dc801b011401886630cd219ac00680550c9e004c88180570dca225c389872b04e600fa02bd3d30d7a5a7c13e821480ab003404680412e6200c2022c00d2351010e162813f007500fe15a801905ca48bcb20803a80631aec006c00d050a004c02a40238576056a006c013056a003415f82cb044200c42b89597051a09cc01182b9056e06ec362833b06423282011c2cb00260064011803a80630b2c0468013056a003411b80190076008c139828d0c3e0a9a011c01305ca061c3628221057e0cec3e587c50ef61f4444f8905033e008c0ad9197034e091a011c01305ca041c00c400d8026003417485510cc602bc9b38897055e03bc1428287011a008c1c280190576091a006c2e700620a140f3800d2e022f22018c00d002600fc146803104e609ec13e82e71d3e154c10a8adf241a1efc021910f0ae2026c2a381b0808704e400e814905460b1201fc00d0272153c30f870d221e02341538237029209cc162403180260254173828d04e6003409c8013006208dc16281492e02443a018c2e7051a09ec0068251006100ee15d81bc8063440cb2180310d2a376c2228015273a411416681a11de609241238eeb07ca39aa009c137024e00a414682970c4600ecbc8929100264f9c2ce8029024e057201dc1270c4600fc2448729241a00ea01fc02929364034146403b9ba209b2019ca37163602040bd402d8076220440a813b005a073c09981cd054a061476587d5007e1eec74e876d02aa078439088810cee05e40be929f0d3e132408e80592dca00cc2b1853d0c66022c3a687af0bce1e1c7df86c705bd00fe76587d50eda05540f0872111fe5094091817d0b1a00a41d3813d2666045c39684050172066492e81a2807704cc3ed8ecb030900b618e8132804708cc1718237051a130c075401783a6010c1b74007850a0b8400b8007191600b417f809d05aa47fc1358f21046600fc011402d85c6005c01d8007005900fe19594048077001c01d8c8b2bc900ee0038c8b03f6003c01d95a10afa49ba01dc007002e0b8c016c2e11775008e7b48e41007e3fbc89b9014800f001c00b8285001e0cc419581b5007647cc08d4007804601140038017050a00b400284d3020100b6195826b005a1032020c8b5002900b68f9830a8047033405880ab000e005c17081e703f6003c198802305c60b5419595f31f22078c0da803b1a660984016403b83f2083c93581ec805b003c2ad8f6500ae087c38487050c9a141c11a886b0879008e066802d05c6322c00382e10086005c119800f230a080c3c59117001e001c8c28017066202c405680ab050a07ec05f831705aa0cac16580410076017c161829900460c1202fcf6500ae1c24382864d066a10bc2744057801e34cc87f82610ab500ee058800f00750106119860924120014afb81b50306184c92a823109ce20ac2ae84ed00be1642016c0cd0162003c00392931f41001e8ff802d05fe027410b801704660b8414281e7017e003c020828f23e643f47b28d330e121794104825f043601b40478111001e015c7d0854122c21e2400380a510ea4322052c00f1fcd015e18b80571eb63e4c05282771eb9029629d86110f4a1e8c0038803222e1eac42d82bd0bba0c1c8cb87d91026029406b9115096a0fd2052c307155a0f040c4839c80af14ec308831722c21e243c68307000e1eb415e80571e763f8202bc53b22c21e2401f861106b616d446a91970e361f543ec87bb1026015c88a9607183e2eb40d98ede80af00fc0f8865300ae03f41fa8c1f1dbe2eb2047c217001e07dc047853b1e223c642db93e104ed023e7058f131e723c6c993851880eb2a4c4ee88f7159d01b602691a51aba1ad2020c02d017e0a641618317060a0b2c011402d85fe02ac00b8285001e4824002829703aa06d417182ff015a085c0078017000a57dc28984e7009a0b840fd802d24da31bc23b848703c601d2016c2ff179e103200bc04123fe0a1400b8055001e01040368017005a0234170828503f6049c0478405002a022416a939d040e457482280a5049637f2052d49d023a0b8c0078abf014a15243cb40a5834237f442484cc811f12ec20691f3019e0b42036c04105c6005c01682e1050a07ec8ff8ce326ee10540a382108083003c00b806d1dae) (q (ReplayFast.packedGroup 6 0x16e0028b8e809f0014091404d800a047a024c00516bd011e0028b88808300145434039800a2d4a01bc005023500ae0028a60804f00145e3401f800a2e42009c005002640bc00795d12bb6000400f975704e25a246f280d3122e40cc33580b2802700ac0098029004e0f7c80d903108fe0e2ca079023202a18c401c80371ed100e6002847f1c82022c9b6810d0a3a141c6ca8909012500de0f885610a76146432985d50f11009e0098001004e3b1a015c18f0025009e9cd80268053000481640138002004c9aa80268027004c7634027800e007e00d86bb2ac25d5c061401387ce40aa004c10d000b004c0158009000a00a4304828d04e600dc00f8de7124202dc00a82c901060b6200fc0370226009c39680470bee17d4055801f000a0ccc0278037004e011c01c801f000a0cccacf80050aea0b540b14027806e00a400f8005081a09bc0134039806e02440898009005200ac002800d1cae10343ce92d50936469c02d805e806f000400f82e3005200241468273005600143048de712420ce48c2800d002a5074218828f0f1a0b643d680830579007e001802b003e0024075401f806e00ac000803904b6001406980090052007c0c797a8803f00240028029183a1aec00f40398002004c0158009000a00a405e84271f5237bc29540378056004c004802908dd00ae015804100260014035800d006e218c9f680012b42013a01bc02b0082004c105402b8082004c02680492eae00dc01c8405000a00aa026c041007210140098009000a0124bab800300560fdc0c789f90d76032c17c4049807210140208013000a0124bab802a809300e40208013000a5d5c06983f72a09010601c85f900820124394809a809300e40208013000a009e199804f004e1d640814027880a0c5c0249333004e021c042814a8093101400980051d0a163406980cf004f00240028029051a09cc01340418002004c020800905c20142020c009005211d402680050072010417783c5048200e4202800100820224004804903c6356a026c009000218ac01c85f900525c3c14680bb1a820024024c02905d901060048029026e4dfa01cc00901e5009e53a815b1686441c5834021a40255f2009c00501190026002808d000e049c002801302de004c00480050042579402794030005008600281130122009c00680411cae440c24d84152d4e4afc8b881670071004e002804d002600342fd8e990199004e8ff975723fe013400281032e6a5582004c00500120084026939324fe004a010c027001200140fd83bd004213ac396840502be245cac8809d116a025c4f44021877a079c0048005005200844418d11088e3ca4933843e80433fdc80283e120010026002800d00d6001400685fb1d32000c06680471a4248bc02684eb01b900160048c8b00090026002800706c9001602480950012001407e840c8013012404a802104be03d2002c0e300120014072804926060e2c18b80950226024401482e105c6016c054805f0962112423b882b045e1d84242405f818e5ea202dc4e71d2e070c289400985c2039402d8009000a00a4a0c405b8052016c024809501ca038400282e300120a3c1198609081a1e744fc93b51dba0f9c991878d0f5a0af407680ff018a11fc702805f1c61039602485fb2a660bc2070c0052b3e0022024c0e5009200a4817404981c201240728ef081c30394763404981c21824024800501ca0e2cacf80d881e744c407940e182020124002860927560382080c04906c903f6304800501c200a41fb841e81df3a844368f4281db42d477c8e831a86437a072c0e50092001430940e58012012400289f9009200a414680050012016c014941907be4f9c95a4049805203b402496b901c903b6014828d27ce03ae014841e81cb07ac91d40ab84861ad202dc0ab000a044c02d80eb0c1203640718317046600a4213838b01da12ec63b818f08fe567c10b8efb051a4a9c07280472aa23b7424580ef01fe03141d18e1f00be39fa077d0ef030255e40b440ed800a02ac0758427042e3bec1f390dc81570014075842700b6182406c8e9104d5016e075860901b2038c0028029022602ac206805b0e26097c96a8317205a109c1fb80ef00920d9c03b81eb2aa207bc1d887fb0ff21dc44208503058e48c4076816881df322ca0440ab800a40b400280ab008e004496c40bd831e4d5405e40eb800a00a487140e380420d92070c8b501b1034674f801a815302a46f68de907b637c2054c4630152437a05ec4271df613b41ee90d081732c6c40f8a6a812b1cb404a40b3871e0e92045c0490115008e15c80228163132c08440af864a156202fc45100bd02b600e84a2815700a40da40a58016089a04ec02923ed026e014862c812b00a405c4091805257da047c1d50019022e0268a1880db0cac848405f8a96519202cc00f078d015e0b9824e80ab1ab416b404584361152021c029001e0a4cbab403983c65754ae0403180520432009d5612eae040a006c00b0086004c01c8187001a071c0ec803113c60e7201cc0430071004e0218012801b0ac40058043001a091412b400d808608440148405033603842f88213059215fc01c8013030e00c436281db0016040c3908159048a09fc21287d50fb21f440df8879279a00eca3f814f0ce20034b4793ed0ae21962021c2b7055a089400581ab0346) (ReplayFast.packedGroup 6 0x2dc06180eb267a4b3c6c280c280870b54021404980ea0292021c021009200c4021800d009a09c40298287241a5c0447d872b115237448ef818b1ba6568401b93bb23e604a404b40438042010a026c04900420a1c80480371cc647ccac180948093008402482f5230a0084028800d04e2520400a83690006011c352841f02e6015c1c48095023233ea024c0211cc6560c467807c808708ccbab854f008500e601c8dd2808f008405a8dd3098e379c06f81a107ca37aa01cc92d07ca3e0a010c02100e20acc03382e111a100860108e53001a097c0078039006e4db40f5851d19160652020c2cb003e025404d8091018602dc07581550cee1c5401d8d1c807f025404d8091018602dca6c80968073394c010800d04be00dc96a8007001e0dc2010c0d1001201c40088021000600ae16582810056273c0e2932f015500860048e53001a01c400880032896007c16582ab004202dc06180eb012a02440728715030e0dc42e994e502da4d6a010d44b003e0b2c15581eb0072174c01f80212ad100fe27a80f280730a349f384be80230a6c00882e924561cac1bc8f948067092415b82b9009d008e18b804e80331b94006c023001a002c01981e1003248843ec803f007229ea01fc03303c20034005801901a6043a01cc0d31755008e0b88019037a008c00f80bb22fd008e019813d037a0034005802302ca0dac0c381b8804700cc011813d037a003400581a7037e091c01c80b1022900e60aa828f0032078491087d90faa1eec414876d03a203a40e581b924e60df492986c525ee039c03f82c1192a0e1c0518088801b00cc0f0801902060c9401c8171001a589c910400d820600e409e803302e201d4006832503c200640de91972af251ac3e8803f037e1f140708ea9250209cc20a400d807200cc081832503c20064006956b2c4e05c201cc0190066040c42680b88047008c01980d300720c9405291c48073034c87740238062006405e8023205d00ce04e807d03ca27dc00c80cb01a6110a00fc03300fa035c00f40338072068c00f8033172621345b84039803e00e440f801f007200cc540884d151100e60198151064a021402f926b00060cac0d24033810e00e40ce816b010a017c198803305a619ac0d380c911520694000807100fa062c18d82cc806700e401981ab003e176c03e801f0e4a498c0eb40398012007c019881f057607942ed808500be00e416980d70192069c2bf8a7d0636399201cc033003e0aec0f2844c8067007c0d180b70066079491087d914121d740418e6f1515007e00f8041009201ac0238039010a017c198926b00b501260358047083200e2023c0c1010e011c046806b0e3601340f2808500be035416984df29ce04fc02d848100921b140c394ab210a0afc61e40d580d6069c28b805a81830214195805e811b45143ec84dd0099021e04380b70dc62a2a043c049011a021c026408d83d203040244087a4a20102024cb6314fe012440f81d6810b08cc046800d010a035400f408580be036c0468085001a004c043902f0bb62a2c062887306422822043c00d010d036e04680f316e2207c54040d79412207c4e640d58082451406284e122ae1f62046c16b001a004c026805f0346176c817808780c2369cabe405f811a2ba400c800d0bb6004c81780612bca2b62027c05f010e2f9c02740b38bb600ca049c1a7016e223c04940af939e071401581fd0fc24a0406b832907e5022637885e903e5020674781971be501d634a807480fb06dc0c2812d00fa02548a287d310c2337c044407d830a06dc09684e10112176c38b94e504e603f203cce2713c901d62c680da8057285ca924027816600ac935802680db125403a4033946e00cc0bd81df020a302c079801517aa2aa40ba88d91416488c58d86870faa1f643e894b90eda45ac5fc8107027e2ffc0ab80f902ed00ce019817b01e600543928100806705ec03c80f3002a1c9473887d5105221e40408c11021200cc5ff8755015e4cc4a3f863107060e42019c10917f20204608801501e601b42f6817b1ce21f448b591b104121f5443c87bb0e4a035403e803303be041460580e9035a30145d487c102aa3a7447a8807072614f40c4814482130204608801501e601b42f6817b1ce21f448b591b104121f5443c87bb0b5e1c9406a803303be248cb148bff035a2ea43e081551d3a08342258657100e0bcc2dd87b681030d2c019406d806601b41a58c1080db03cc00a86e7155203cc2c2817b1ce21f5443c87bb0eda2dc403c8033010201dc084925b00da2ea433b87c105ee43c4ad787451bb904260a7815502ae2ea45ff86911019041e0bd80f3002a0cbca08930d041258d45b840f98ef6061c07c80e6820b13f4004410183c20d4c3ea876d08b503f68f9803681ef19548f581a881b7036c00c4075996e050a002c00500e903d6002843281e7001407b4053800a014a076c005088103ae002830481cb001417e40e3800a041200cc0050031038600282e481bb001414440cf800a0502065c00508f5031e00281248187001416140bd800a39a205dc005053902de00282988167001413240ab800a042a054c0052d31029600280a4813b0014110409b800a083a04bc0050401025600281f8812700140fa4091800a07b2045c0050b59022600281dc810f00140dd406b800a281202fc005025d))) (q (q (ReplayFast.packedGroup 6 0x3b400580070021002e005800e80230014004800b00220b8c07a4011801200140058053051a000400782610031003e002800104ce008c013400b80e20016005826b004e0054006827106565014142800b004e0054006826b04e20caca028273001e005c00480048017002c17182ab003609a401380150006002c004805d014e4dbca9a80310aaa026428280590055002e008825f06560c5c03b80270012002a008c01b004e005402e80690022003c12f917b00320a32008c06f004e002400180790086015486084790a51002e020804d006d00260058009002a009a004c3310022000400480290026099c00f803f007a062a014c1e3008a00a401c840c8053099c01a8285006600a4016802f04ba0532016c02d04ce166c000805100be0b3a022c263009a1032004c011000200240388267008a59d401f404580e20004022818b007d011693388a8802701c4008c00904e2004c03382b30021009628384e303222422011c2e900ae01bc063804708f200949cb40199c46107a005c00b004d004e1348018800b0cac1358013041200843088023018a0012020c28f008100360069520803f011400f406f801a01ba03dc28f01d501e60068d0a80eb02b400f406d9a66007a035c28f0185018614780b680bf4e1c00f405d801a583a02dd533003d015e00692cc80ab50e400f404f9706007a026d2d5003d012e147809a808f0a3c04a4043851e024201fc00d273900e68f9801e806b087400f4033853e007a016c27d003d00a613d801e804f00347b440258436007a010c00d1f3d005e0068fa080273acc006c013001a0184006800f00425d5c00b400d80260034012802105e9009600b8025000e0a341398032804b0b8400b800705c60a340128001097e2e7c7118fc70a0e44cc09a402580421d6200bc00d002700941458013004209c40008025002e009c12a8dfc804f004c01082710002099c2b8801700860ba404f86ad0d4e08ac41c8dfc804b004c0218021007e0004014803100ba153c1438267009a0c0cb80872b004a13dc2e1802d002a009a014c029002600fc01082670002005cb328de68053005c01f80010042015c0d094af2a05009e0148017802e009c1458034804f005c0218013050e00840134035802e00c40218013007e01742a7828705d20004026920d2e024d0c3958dd1042a170c016801504e900b601095a1006e47cc20180f101b9005e00b8013008600840168285004f0c0c1334017804e005c01081a100ad005e00b80b301b1005e016828501fa009c0108013005a099c0218285060656841388571002e012c06180eb019a07ec01b8749179e08c41658093011d00b600b8027002600841388267005e0a34180821b043a0a8414f8f6504fa33ec12e812b1a72078c0168003050223ec10c402d8026008413882e706be142400185290b42009200bc013008600841748267002e009c02b80212cfe00e40d040178026010c1748017005a009c02b80130042099c1388571006e03d401c82292b4201543ce8094805b05cc0014017802600841338017005a00d402b403f8026008413840358042527401a803f2cca07da01fc04305d20084a4e80398086126c8b8802109e203d201ad49d2cca21b4750402d80023d02013c01300420004138401780260084749401385c20b8c1198027002e004c00780211f06001c6e9841f04760bb2013c017001e004c84f401785c2001c1718233002e0f84009800f00720f940108ef90506540a00bc0170026003c84e8ee104c20f7c1468e232125005e17182330042004c00b93c30f1a1eb4195800f0afe09ac01380390752011a013c57f119e402475a828f0615004e1708013001e01ac0098027004200047424027800e08cc5dc87890f5e004c000802104d608241958331062e010c17180290c220f541658005004e09cc027802d0976381401a845f19ce39f402f8e891c9e354c43d819301f605541ff40358596038c01f813f035203dc03c402d804200b404086d5018a37b2016cde107ce381a014c0211c81004e0038001001e004c871802d0a82003c009902f008600a401a805b01fe01f482c90c9023a22cc03d8014806b0b8c119803503fe1e2440b80010042003c23f805b01fe5cac87390d90c2601b4b57405b801e3bf2016c2e3001e004c119803503fe1e443b28043005200b482c90e721be047402d402d801e004c77e4029801e3d0c009c013005200041958331062e3bec07f83d5005a09cc2ed804e802701d41718233006a07fc3c487af00020084135820906560cc40078317008601fc009861107aa00140138273009e03fc8838ed110e2482c077407f897608cc01a81ff0f1a1eb4000802104d608241b3832b06620c5c1d983d505964f9c14780130c223ad400280c5019e02841a74075800201d486e807500020f9c77d4075804201d4009861107aa09cc591802280eb004c3088001004209ac104832b06620014270802680d70084743405f804237aa02dc4572701010e02d80430002008416a97570019016e021800100423262026c02100a5010e16d82dd0086001c02182bf00b6013400a95ab0f6501361428021017e07ec026807d001200dc8f9801f012a59ec45480cf22f101360108917006e47cc026405b8042402402d8043050a03f404a405bab06398a02bc01501e602cc817404d81ca) (ReplayFast.packedGroup 2 0x1034159801d00c6376c012807500b6013c13985e500060a1405783b31111003e03d804300c201ac02587150cee00ec43b9425008d002e00282e104d1001e003857b093601cc002802f05b60b841819171169a0a1c142967517ba00cc69c82b303c609c400085070679001e00282e10552099a002c0050012)) (q (ReplayFast.packedGroup 1 0x14013801500020b84005400180120004054803e8017003400d805c80070014003800b0002009c00a803f00ca1f94004857f05b60c34007804d00da) (ReplayFast.packedGroup 0 0x60024000808b0041000e000802700920052000c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40924 : (runProg 6 (evenMask 217) (s40924,get4 s40924 0) p40924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s40924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z7508 u88 88),(R u1 Z3 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4960 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 Z2013 104),(R Z5779 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2849 127),Z6739,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z158,Z3864,(R (R Z7680 u44 44) u108 108),Z158⟩,⟨Z1065,(R (R Z5092 u78 78) u100 100),Z1065,Z1065⟩,⟨(R Z2212 u44 44),Z6007,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6873,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z370,Z4360,Z370,Z370⟩,⟨Z1375,(R Z5251 u93 93),Z1375,Z1375⟩,⟨(R Z2477 u44 44),(R Z6203 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z7031,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4811,Z618,Z618⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨Z2655,Z6558,Z2655,Z2655⟩,⟨Z3462,(R Z7234 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3706,(R Z7545 u88 88),(R u65 Z27 65)⟩,⟨Z951,(R (R Z4998 u76 76) u93 93),Z951,Z951⟩,⟨Z2096,(R Z5836 u126 126),Z2096,Z2096⟩,⟨(R u104 Z2888 104),(R Z6762 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3915,(R (R Z7762 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z5152 u78 78) u100 100),Z1168,Z1168⟩,⟨Z2328,Z6062,Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R (R Z6896 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4584 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1411 32),Z5289,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2528 113),Z6312,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4866 u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1817,(R Z5612 u100 100),Z1817,Z1817⟩,⟨Z2688,(R (R Z6610 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3517,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R (R Z7573 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z977,(R (R Z5035 u76 76) u126 126),Z977,Z977⟩,⟨Z2134,Z5860,Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4070 u76 76),Z7793,(R u38 Z251 38)⟩,⟨Z1247,(R (R Z5182 u78 78) u126 126),Z1247,Z1247⟩,⟨Z2351,(R Z6102 u82 82),Z2351,Z2351⟩,⟨Z3124,(R Z6947 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z482 u26 26),(R Z4748 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1473 u31 31),Z5308,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u49 Z2545 49),(R Z6378 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7164 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),Z4899,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5648,Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3585,(R (R Z7338 u44 44) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z113,Z3823,Z7643,Z113⟩,⟨Z1005,(R (R Z5055 u76 76) u126 126),Z1005,Z1005⟩,⟨Z2168,Z5943,Z2168,Z2168⟩,⟨Z2994,Z6840,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z320 15),(R Z4206 u93 93),(R (R Z7845 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5217,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u38 Z2368 38),(R (R Z6151 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u30 30),(R (R Z6996 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4777,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5452 u93 93),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6455,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7203 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1941 38),(R Z5702 u93 93),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2792 86),Z6713,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3633,(R (R Z7463 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4965 u76 76) u126 126),Z917,Z917⟩,⟨(R u104 Z2066 104),(R Z5784 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩⟩,⟨⟨Z162,Z3874,Z7684,Z162⟩,⟨(R u86 Z1112 86),(R Z5100 u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4444,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1382,(R Z5255 u93 93),Z1382,Z1382⟩,⟨(R u104 Z2500 104),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4831,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1785,Z5503,Z1785,Z1785⟩,⟨Z2665,Z6566,Z2665,Z2665⟩,⟨Z3488,(R Z7253 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7556 u88 88),(R u65 Z31 65)⟩,⟨Z964,(R (R Z5013 u76 76) u100 100),Z964,Z964⟩,⟨Z2108,Z5847,Z2108,Z2108⟩,⟨(R u104 Z2899 104),(R (R Z6774 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,Z7766,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z5156 u78 78) u100 100) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6070,Z2338,Z2338⟩,⟨Z3101,Z6900,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),Z4662,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1418 u26 26),Z5293,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2532 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R Z7094 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R Z5616 u100 100) u126 126),Z1834,Z1834⟩,⟨(R Z2696 u100 100),Z6615,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3536,(R Z7290 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7604,(R u65 Z65 65)⟩,⟨Z981,(R (R Z5041 u76 76) u126 126),Z981,Z981⟩,⟨Z2142,(R Z5865 u126 126),Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R Z6805 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4111 u76 76),(R (R Z7810 u44 44) u108 108),(R u86 Z276 86)⟩,⟨(R Z1260 u26 26),(R Z5187 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2356 38),(R Z6114 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3140 63),(R Z6955 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4753 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u32 Z1624 32),(R Z5312 u126 126),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2549 49),(R Z6390 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3341,Z7170,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),(R Z4903 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1917,(R Z5652 u126 126),Z1917,Z1917⟩,⟨(R u113 Z2739 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R (R Z7365 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7649,(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5061 u78 78) u93 93),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2172,Z5958,Z2172,Z2172⟩,⟨(R u90 Z3006 90),Z6846,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4224,Z7849,(R u79 Z335 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5221 u126 126),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6162,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3235 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4781,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1723 38),(R Z5467 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2610 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4927 u76 76) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z5707 u93 93) u126 126),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2811 63),Z6723,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,Z7488,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7530 u88 88),(R u65 Z19 65)⟩,⟨Z937,(R Z4984 u76 76),Z937,Z937⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5788 u100 100) u126 126),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2872,(R Z6749 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z179,Z3878,Z7737,Z179⟩,⟨Z1130,(R Z5123 u78 78),Z1130,Z1130⟩,⟨(R Z2240 u108 108),Z6030,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6881,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4560 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1390,(R Z5270 u100 100),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R Z6226 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z4839 u93 93) u100 100),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1789,(R Z5507 u126 126),Z1789,Z1789⟩,⟨Z2670,(R (R Z6582 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3495,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5017 u76 76) u100 100),Z969,Z969⟩,⟨Z2113,(R Z5851 u126 126),Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4011 u100 100),(R (R Z7782 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u32 Z1190 32),(R Z5173 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2342,(R (R Z6083 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3112,(R Z6909 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),(R Z4734 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1435 90),(R Z5297 u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2536 113),Z6342,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7132 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),Z4886,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5634,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3555,(R Z7308 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3774,(R (R Z7618 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z985,(R (R Z5046 u76 76) u126 126),Z985,Z985⟩,⟨Z2146,Z5869,Z2146,Z2146⟩,⟨Z2966,Z6815,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),(R Z4138 u78 78),Z7815,(R u15 Z302 15)⟩,⟨Z1277,(R (R Z5191 u78 78) u126 126),Z1277,Z1277⟩,⟨Z2360,Z6130,Z2360,Z2360⟩,⟨Z3182,(R (R Z6966 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R Z4764 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5439,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u113 Z2569 113),Z6414,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7180 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),(R (R Z5669 u93 93) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,(R (R Z6684 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3614,(R (R Z7389 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7657,(R u65 Z129 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5067 u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2182,(R Z5974 u88 88),Z2182,Z2182⟩,⟨Z3018,Z6852,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4242,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1345,Z5240,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7014,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z576,(R Z4801 u93 93),Z576,Z576⟩,⟨Z1758,(R (R Z5472 u100 100) u126 126),Z1758,Z1758⟩,⟨(R u113 Z2624 113),Z6486,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R (R Z7214 u82 82) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z5767 u100 100) u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),Z6729,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R Z7497 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R Z7537 u88 88),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4990 u76 76) u126 126),Z941,Z941⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R Z2883 u40 40),(R Z6756 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3882,(R (R Z7754 u44 44) u108 108),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1153 u31 31),(R (R Z5136 u78 78) u93 93),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2318,Z6042,Z2318,Z2318⟩,⟨Z3082,Z6888,Z3082,Z3082⟩⟩,⟨⟨Z406,(R Z4577 u100 100),Z406,Z406⟩,⟨(R u32 Z1399 32),(R Z5275 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2524 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4862 u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1812 u100 100),(R Z5595 u93 93),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,Z6594,Z2680,Z2680⟩,⟨Z3501,(R Z7270 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7564 u88 88),(R u1 Z40 1)⟩,⟨Z973,(R Z5031 u76 76),Z973,Z973⟩,⟨Z2125,(R Z5856 u126 126),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R Z6794 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4047 u126 126),(R (R Z7789 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u32 Z1200 32),(R (R Z5177 u78 78) u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2347,Z6091,Z2347,Z2347⟩,⟨(R Z3120 u108 108),(R Z6915 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,(R (R Z4741 u76 76) u100 100),Z459,Z459⟩,⟨(R (R Z1468 u30 30) u31 31),Z5304,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨Z2541,(R Z6362 u88 88),Z2541,Z2541⟩,⟨Z3322,Z7150,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),Z4891,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1875 38),Z5639,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2713 49),Z6659,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3572,(R Z7317 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R (R Z7625 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z989,(R Z5051 u76 76),Z989,Z989⟩,⟨Z2156,Z5879,Z2156,Z2156⟩,⟨(R Z2988 u26 26),Z6821,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4180 u78 78),(R (R Z7835 u44 44) u108 108),(R u15 Z314 15)⟩,⟨(R u90 Z1318 90),(R Z5212 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2364,Z6139,Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R (R Z6977 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z525 15),Z4771,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5444 u93 93) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6434,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R Z7186 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4916 u76 76) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),(R Z5690 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2765 38),Z6695,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3618,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z146,Z3860,(R (R Z7673 u44 44) u108 108),Z146⟩,⟨(R Z1048 u22 22),(R Z5071 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2186 u108 108),Z5992,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3031 63),Z6860,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z354,(R Z4332 u100 100),Z354,Z354⟩,⟨(R Z1366 u31 31),Z5245,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4807,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1762 u100 100),Z5490,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6540,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7228 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z5773 u100 100) u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2840 127),(R Z6734 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3656,(R Z7503 u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z7509 u88 88),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R Z4962 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2029,(R Z5781 u100 100),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6740,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z159,Z3866,(R (R Z7681 u44 44) u108 108),Z159⟩,⟨(R Z1075 u93 93),(R Z5095 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2214 u44 44),(R (R Z6010 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4362,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1376,(R Z5252 u93 93),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6210 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z7032,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4812 u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1772,Z5496,Z1772,Z1772⟩,⟨Z2656,Z6559,Z2656,Z2656⟩,⟨Z3463,(R Z7235 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z28 65)⟩,⟨Z952,(R (R Z4999 u76 76) u93 93),Z952,Z952⟩,⟨Z2104,Z5840,Z2104,Z2104⟩,⟨(R u104 Z2891 104),(R Z6763 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3934 u100 100),Z7763,(R u1 Z206 1)⟩,⟨Z1174,(R (R Z5153 u78 78) u100 100),Z1174,Z1174⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z6897,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4587 u100 100) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1412 32),Z5290,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2529 113),Z6314,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7091 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4867 u100 100) u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1821,(R Z5613 u100 100),Z1821,Z1821⟩,⟨Z2691,(R (R Z6611 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3519,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R (R Z7592 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z978,(R Z5038 u76 76),Z978,Z978⟩,⟨Z2135,(R Z5861 u126 126),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4084 u76 76) u100 100),(R (R Z7803 u44 44) u108 108),(R u38 Z256 38)⟩,⟨Z1248,(R Z5183 u78 78),Z1248,Z1248⟩,⟨Z2352,(R Z6103 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6949 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4749 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5309 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7165 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4900 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R Z5649 u126 126),Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3586,Z7340,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7644,(R u65 Z115 65)⟩,⟨Z1006,(R (R Z5056 u76 76) u126 126),Z1006,Z1006⟩,⟨Z2169,Z5951,Z2169,Z2169⟩,⟨(R u90 Z2995 90),(R (R Z6843 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4214 u100 100),(R (R Z7846 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5218,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2375,Z6154,Z2375,Z2375⟩,⟨(R u63 Z3232 63),Z6997,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4778,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5453 u93 93) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6458,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z7205 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R Z4922 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1942 38),(R Z5703 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6714 u82 82),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3637,(R (R Z7479 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7527 u88 88),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4979 u76 76) u93 93),Z922,Z922⟩,⟨(R u104 Z2076 104),(R (R Z5785 u100 100) u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2860,Z6746,Z2860,Z2860⟩⟩,⟨⟨Z164,Z3875,Z7685,Z164⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5101 u78 78) u126 126),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2236 u108 108),Z6018,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6878,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4454,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1387,(R Z5256 u93 93),Z1387,Z1387⟩,⟨(R Z2503 u108 108),(R Z6218 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7037 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4835,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5504,Z1786,Z1786⟩,⟨Z2666,Z6570,Z2666,Z2666⟩,⟨Z3489,(R Z7254 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z32 65)⟩,⟨Z965,(R (R Z5014 u76 76) u100 100),Z965,Z965⟩,⟨Z2109,Z5848,Z2109,Z2109⟩,⟨(R u104 Z2902 104),Z6775,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3983,Z7767,(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R Z5168 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,Z6072,Z2339,Z2339⟩,⟨Z3106,(R Z6901 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),Z4710,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1422 90),Z5294,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2533 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4882 u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5628,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2697 u100 100),Z6618,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3546,(R Z7291 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R Z7607 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z982,(R Z5043 u76 76),Z982,Z982⟩,⟨Z2143,Z5866,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4114 u76 76),(R (R Z7811 u44 44) u108 108),(R u86 Z285 86)⟩,⟨(R u90 Z1264 90),(R Z5188 u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2357 38),Z6118,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3162 127),(R Z6957 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4755 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5431 u93 93),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u49 Z2550 49),(R Z6394 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3345,(R (R Z7174 u82 82) u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4904 u76 76) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R (R Z5665 u93 93) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7372 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7650,(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5063 u78 78) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2179,Z5959,Z2179,Z2179⟩,⟨(R u90 Z3007 90),Z6847,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4230,Z7850,(R u79 Z340 79)⟩,⟨Z1341,(R Z5235 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6166,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3237 63),Z7008,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,Z4782,Z567,Z567⟩,⟨(R u38 Z1724 38),(R Z5469 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2621 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R (R Z7211 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z793 79),(R Z4929 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5761 u100 100),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6726 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,(R Z7489 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7533 u88 88),(R u65 Z20 65)⟩,⟨Z938,(R Z4987 u76 76),Z938,Z938⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5820,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2877,(R (R Z6750 u82 82) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3879,(R (R Z7743 u44 44) u108 108),(R (R Z189 u76 76) u100 100)⟩,⟨Z1132,(R Z5124 u78 78),Z1132,Z1132⟩,⟨Z2241,Z6031,Z2241,Z2241⟩,⟨Z3068,Z6882,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z394 104),(R Z4568 u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1392,(R Z5272 u100 100),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z6230 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z7051 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4846 u93 93),Z676,Z676⟩,⟨Z1791,(R Z5508 u126 126),Z1791,Z1791⟩,⟨Z2671,(R (R Z6583 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3496,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7561 u88 88),(R u1 Z37 1)⟩,⟨Z970,(R (R Z5018 u76 76) u100 100),Z970,Z970⟩,⟨Z2115,(R Z5852 u126 126),Z2115,Z2115⟩,⟨(R u49 Z2921 49),Z6790,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u100 100),Z7783,(R u65 Z232 65)⟩,⟨(R u32 Z1191 32),(R Z5174 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2343,(R (R Z6084 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3115,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),(R Z4736 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5299,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7140 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4887,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R u49 Z2701 49),Z6626,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3559,(R Z7310 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7620,Z88⟩,⟨Z986,(R Z5047 u76 76),Z986,Z986⟩,⟨Z2153,(R Z5870 u126 126),Z2153,Z2153⟩,⟨Z2968,Z6817,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4150 u78 78) u100 100),Z7817,(R u15 Z305 15)⟩,⟨(R Z1287 u93 93),(R (R Z5192 u78 78) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2361,Z6134,Z2361,Z2361⟩,⟨Z3188,Z6967,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R Z4765 u78 78),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5440,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2570 113),Z6418,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R Z5670 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2753,(R (R Z6686 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3615,(R (R Z7390 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R (R Z7662 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1023,(R Z5068 u78 78),Z1023,Z1023⟩,⟨(R Z2183 u108 108),Z5978,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3023 63),Z6854,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4250 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7015,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,(R Z4803 u100 100),Z579,Z579⟩,⟨(R (R Z1759 u100 100) u102 102),Z5481,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6534,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7218 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5770 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2829,Z6730,Z2829,Z2829⟩,⟨Z3651,(R Z7498 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z24 65)⟩,⟨Z948,(R (R (R Z4992 u76 76) u93 93) u100 100),Z948,Z948⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨(R Z2884 u40 40),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3884,(R (R Z7759 u44 44) u108 108),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1154 u31 31),(R (R Z5149 u78 78) u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2319,(R Z6046 u88 88),Z2319,Z2319⟩,⟨Z3086,Z6891,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R Z4578 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1400 32),(R (R Z5276 u100 100) u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2525 113),(R Z6294 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7080,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z693,(R Z4863 u100 100),Z693,Z693⟩,⟨(R Z1813 u100 100),(R Z5596 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6598,Z2682,Z2682⟩,⟨Z3505,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7565 u88 88),(R u1 Z41 1)⟩,⟨Z974,(R Z5032 u76 76),Z974,Z974⟩,⟨Z2130,Z5857,Z2130,Z2130⟩,⟨(R u113 Z2940 113),(R Z6796 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4050 u76 76) u78 78),(R (R Z7790 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u32 Z1202 32),(R Z5179 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨(R Z3121 u108 108),(R (R Z6927 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z460,(R Z4744 u76 76),Z460,Z460⟩,⟨(R (R Z1469 u30 30) u31 31),Z5305,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u49 Z2542 49),(R Z6364 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7151,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),(R Z4893 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1879 38),Z5640,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2718 49),Z6662,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3575,(R Z7318 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R (R Z7626 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z990,(R Z5052 u76 76),Z990,Z990⟩,⟨(R Z2157 u44 44),Z5883,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2989 u26 26),(R (R Z6824 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4182 u78 78),(R (R Z7836 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5214,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2365 38),Z6146,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3200 u30 30),Z6979,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4772 u93 93),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u93 93),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),Z6438,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,(R Z7194 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4917 u76 76) u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1932 38),(R Z5691 u93 93),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2767 38),Z6702,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3619,(R Z7409 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z150,Z3861,Z7674,Z150⟩,⟨(R u86 Z1052 86),(R (R Z5072 u78 78) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u63 Z3035 63),Z6861,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z356,Z4346,Z356,Z356⟩,⟨Z1369,(R Z5246 u126 126),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4808,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1763 u102 102),Z5491,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7229 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4954 u76 76) u93 93),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5776 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2841 127),Z6735,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3660,(R Z7504 u88 88),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7510 u88 88),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),(R Z4963 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2064 104),(R (R Z5782 u100 100) u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),(R (R Z6743 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z160,Z3868,Z7682,Z160⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5098 u78 78),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2229,(R (R Z6011 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4366 u126 126),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1377,(R Z5253 u93 93),Z1377,Z1377⟩,⟨(R u104 Z2494 104),(R Z6211 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3254 127),Z7033,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4826 u93 93),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨Z2658,Z6562,Z2658,Z2658⟩,⟨Z3465,(R Z7249 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7553 u88 88),(R u65 Z29 65)⟩,⟨Z960,(R (R Z5000 u76 76) u93 93),Z960,Z960⟩,⟨Z2105,Z5843,Z2105,Z2105⟩,⟨Z2896,Z6767,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z207 1),Z3962,Z7764,(R u1 Z207 1)⟩,⟨(R Z1176 u88 88),(R (R Z5154 u78 78) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨(R Z3097 u44 44),Z6898,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4588 u100 100) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1413 32),(R Z5291 u126 126),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7092 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4876,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,(R Z5614 u100 100),Z1822,Z1822⟩,⟨(R Z2694 u100 100),(R (R Z6612 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,(R Z7287 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7600 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z979,(R Z5039 u76 76),Z979,Z979⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R Z6803 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4095 u76 76),(R (R Z7808 u44 44) u108 108),(R u38 Z262 38)⟩,⟨(R Z1257 u26 26),(R Z5185 u78 78),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2354,Z6107,Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R Z6951 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4750 u76 76) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5310,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R Z7166 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),Z4901,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z5650,Z1912,Z1912⟩,⟨(R u113 Z2733 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R (R Z7357 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R (R Z7647 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1016,(R Z5058 u78 78),Z1016,Z1016⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z6844,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4216 u100 100),(R (R Z7847 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R u90 Z1330 90),Z5219,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6155,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3233 63),Z6999,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4779,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5465 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2607 49),Z6462,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,(R (R Z7206 u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4924 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1943 38),(R Z5705 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R Z6717 u88 88),Z2806,Z2806⟩,⟨Z3639,(R (R Z7480 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R Z7528 u88 88),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4981 u76 76) u100 100),Z935,Z935⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5786 u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2863,Z6747,Z2863,Z2863⟩⟩,⟨⟨Z165,Z3876,Z7733,Z165⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5117 u78 78) u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2237 u108 108),Z6022,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6879,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4462,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1388,(R (R Z5257 u93 93) u126 126),Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z6219 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4836,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,(R Z5505 u126 126),Z1787,Z1787⟩,⟨Z2667,Z6578,Z2667,Z2667⟩,⟨Z3491,(R Z7255 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5015 u76 76) u100 100),Z966,Z966⟩,⟨Z2110,(R Z5849 u126 126),Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6776,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3990,Z7768,(R u65 Z225 65)⟩,⟨(R u32 Z1187 32),(R Z5169 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2340,Z6078,Z2340,Z2340⟩,⟨Z3108,(R Z6905 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),Z4714,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),Z5295,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),Z6334,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4883,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5629,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2698 u100 100),Z6622,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3547,(R Z7292 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z7608,(R u65 Z68 65)⟩,⟨Z983,(R Z5044 u76 76),Z983,Z983⟩,⟨Z2144,(R Z5867 u126 126),Z2144,Z2144⟩,⟨Z2961,Z6812,Z2961,Z2961⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4122 u78 78),Z7812,(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1265 90),(R (R Z5189 u78 78) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,Z6122,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6959,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4758 u78 78) u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u32 (R (R Z1628 u30 30) u31 31) 32),(R Z5433 u100 100),(R u32 (R (R Z1628 u30 30) u31 31) 32),(R u32 (R (R Z1628 u30 30) u31 31) 32)⟩,⟨(R u49 Z2551 49),(R Z6398 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R Z7176 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4906 u76 76) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R (R Z5667 u93 93) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,Z7374,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R (R Z7655 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z1020 u82 82),(R Z5065 u78 78),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2180,(R Z5962 u82 82),Z2180,Z2180⟩,⟨(R u90 Z3011 90),Z6848,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4232,Z7852,(R u79 Z341 79)⟩,⟨Z1343,(R Z5237 u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z568,(R Z4783 u126 126),Z568,Z568⟩,⟨(R u38 Z1725 38),(R Z5470 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2622 113),Z6478,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R (R Z7212 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z4930 u76 76),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5765 u100 100),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2815 63),Z6727,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7491 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z939,(R Z4988 u76 76),Z939,Z939⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5821,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6752 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z190 u100 100),Z3880,Z7744,(R Z190 u100 100)⟩,⟨Z1133,(R Z5125 u78 78),Z1133,Z1133⟩,⟨Z2295,(R Z6034 u82 82),Z2295,Z2295⟩,⟨Z3071,Z6883,Z3071,Z3071⟩⟩,⟨⟨(R u104 Z397 104),(R Z4572 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1393,(R Z5273 u100 100),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7054 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z682,(R Z4860 u100 100),Z682,Z682⟩,⟨Z1808,(R (R Z5588 u93 93) u100 100),Z1808,Z1808⟩,⟨Z2673,(R (R Z6584 u44 44) u108 108),Z2673,Z2673⟩,⟨Z3498,(R Z7268 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7562 u88 88),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5019 u76 76) u100 100),Z971,Z971⟩,⟨Z2116,Z5853,Z2116,Z2116⟩,⟨(R u49 Z2927 49),Z6791,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4040,(R (R Z7787 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1192,(R Z5175 u78 78),Z1192,Z1192⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R Z6913 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5300,Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6350 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),(R Z4888 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1873 38),Z5636,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2706 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R (R Z7623 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z987,(R Z5048 u76 76),Z987,Z987⟩,⟨Z2154,(R Z5871 u126 126),Z2154,Z2154⟩,⟨Z2977,Z6819,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4152 u78 78) u100 100),(R (R Z7833 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5209,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u38 Z2362 38),Z6135,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3194,Z6972,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4766 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7184 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R Z4913 u76 76) u78 78),Z758,Z758⟩,⟨(R u38 Z1929 38),(R (R (R Z5671 u93 93) u100 100) u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),(R (R Z6687 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3616,Z7395,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z7663,Z139⟩,⟨Z1037,(R Z5069 u78 78),Z1037,Z1037⟩,⟨(R Z2184 u108 108),Z5982,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,Z4318,Z349,Z349⟩,⟨Z1356,Z5243,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,Z4805,Z586,Z586⟩,⟨(R (R Z1760 u100 100) u102 102),Z5486,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6538,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7219 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4935 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5771 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6731 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3652,(R Z7500 u88 88),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R Z7542 u88 88),(R u65 Z25 65)⟩,⟨Z949,(R (R Z4994 u76 76) u93 93),Z949,Z949⟩,⟨Z2086,(R Z5834 u126 126),Z2086,Z2086⟩,⟨(R Z2885 u40 40),(R Z6760 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z194,Z3885,(R (R Z7760 u44 44) u108 108),Z194⟩,⟨(R Z1155 u31 31),(R (R Z5150 u78 78) u100 100),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨Z3093,Z6892,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R Z4579 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1401 32),Z5285,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7085 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4864 u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1814 u100 100),(R Z5610 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,Z6606,Z2684,Z2684⟩,⟨Z3506,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7566 u88 88),(R u1 Z42 1)⟩,⟨Z975,(R Z5033 u76 76),Z975,Z975⟩,⟨Z2131,Z5858,Z2131,Z2131⟩,⟨(R u113 Z2943 113),(R Z6798 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,(R Z4054 u76 76),Z7791,Z244⟩,⟨(R Z1205 u22 22),(R Z5180 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2349,Z6096,Z2349,Z2349⟩,⟨(R Z3122 u108 108),Z6929,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z470,(R Z4746 u76 76),Z470,Z470⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5306 u126 126),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2543 49),(R Z6366 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7158 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1880 38),Z5643,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2719 49),Z6663,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,(R Z7319 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z7627,(R u1 Z101 1)⟩,⟨Z995,(R (R Z5053 u76 76) u126 126),Z995,Z995⟩,⟨(R Z2158 u44 44),(R Z5899 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2990 u26 26),Z6826,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),Z4194,(R (R Z7843 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5215,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2366 38),Z6147,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3201 u30 30),Z6980,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4774 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5450 u93 93),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6442,Z2594,Z2594⟩,⟨Z3397,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4918 u76 76) u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),(R Z5699 u93 93),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2775 u22 22),Z6706,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R (R Z7429 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3862,(R (R Z7678 u44 44) u108 108),Z152⟩,⟨(R u86 Z1053 86),(R Z5089 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2188 u108 108),Z5998,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z359,Z4354,Z359,Z359⟩,⟨Z1370,(R (R Z5248 u93 93) u100 100),Z1370,Z1370⟩,⟨Z2454,(R Z6199 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2645,(R (R Z6551 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3458,(R Z7230 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4956 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5777 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2846 127),Z6736,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R Z7506 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z7523 u88 88),(R u1 Z6 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4964 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2065 104),(R Z5783 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z6744,Z2855,Z2855⟩⟩,⟨⟨Z161,Z3873,Z7683,Z161⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5099 u78 78),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4432 u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1381,(R Z5254 u93 93),Z1381,Z1381⟩,⟨(R u104 Z2495 104),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3256 127),Z7034,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4828 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1774,(R Z5502 u126 126),Z1774,Z1774⟩,⟨Z2664,Z6564,Z2664,Z2664⟩,⟨Z3467,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7554 u88 88),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z5001 u76 76) u93 93) u126 126),Z961,Z961⟩,⟨Z2107,(R Z5846 u126 126),Z2107,Z2107⟩,⟨(R u104 Z2897 104),Z6769,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3978 u78 78),Z7765,(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R (R Z5155 u78 78) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,Z6067,Z2331,Z2331⟩,⟨Z3099,Z6899,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,Z5292,Z1414,Z1414⟩,⟨(R u113 Z2531 113),Z6326,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7093 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5615 u100 100),Z1828,Z1828⟩,⟨Z2695,Z6614,Z2695,Z2695⟩,⟨Z3525,(R Z7288 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z7601,(R u65 Z63 65)⟩,⟨Z980,(R Z5040 u76 76),Z980,Z980⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6804 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4106 u76 76),(R (R Z7809 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R Z1259 u26 26),(R (R Z5186 u78 78) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,Z6110,Z2355,Z2355⟩,⟨(R u63 Z3139 63),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4751 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u32 Z1623 32),(R Z5311 u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2548 49),(R Z6386 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3331,Z7167,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z749 79),(R Z4902 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,(R Z5651 u126 126),Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7648,(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5060 u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2171,Z5955,Z2171,Z2171⟩,⟨Z3005,Z6845,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z334 79),Z4222,(R (R Z7848 u44 44) u108 108),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5220,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6158,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3234 63),Z7000,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4780,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z5466 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2609 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R (R Z7207 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4925 u76 76) u93 93),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1944 38),(R (R Z5706 u93 93) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2808 63),Z6721,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R (R Z7481 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7529 u88 88),(R u1 Z18 1)⟩,⟨Z936,(R Z4983 u76 76),Z936,Z936⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5787 u100 100) u126 126),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2866,(R Z6748 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z173,Z3877,(R (R Z7736 u44 44) u108 108),Z173⟩,⟨Z1129,(R Z5120 u78 78),Z1129,Z1129⟩,⟨(R Z2238 u108 108),Z6026,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6880,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4476 u93 93) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1389,(R Z5269 u100 100),Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R Z6222 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R Z7043 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4837 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z5506,Z1788,Z1788⟩,⟨Z2669,Z6579,Z2669,Z2669⟩,⟨Z3493,(R Z7256 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R (R (R Z7559 u44 44) u88 88) u108 108),Z35⟩,⟨Z967,(R (R Z5016 u76 76) u100 100),Z967,Z967⟩,⟨Z2112,Z5850,Z2112,Z2112⟩,⟨Z2912,Z6777,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R (R Z7771 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1189,(R Z5170 u78 78),Z1189,Z1189⟩,⟨Z2341,(R (R Z6082 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3110,(R Z6907 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4733 u76 76) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,Z5296,Z1429,Z1429⟩,⟨(R u113 Z2535 113),Z6335,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7114,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z732 15),Z4885,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5630,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2699 u100 100),Z6623,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3553,(R (R Z7302 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,Z7611,(R u65 Z70 65)⟩,⟨Z984,(R Z5045 u76 76),Z984,Z984⟩,⟨Z2145,(R Z5868 u126 126),Z2145,Z2145⟩,⟨Z2965,(R (R Z6813 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4130 u78 78),Z7813,Z300⟩,⟨(R u90 Z1271 90),(R Z5190 u78 78),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u38 Z2359 38),Z6123,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6965,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z512,(R Z4761 u78 78),Z512,Z512⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5436,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u113 Z2568 113),Z6410,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z7178 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4908 u76 76) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R (R Z5668 u93 93) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R (R Z7388 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,Z7656,(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),(R Z5066 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2181,Z5970,Z2181,Z2181⟩,⟨(R Z3012 u126 126),(R (R Z6851 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4238,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1344,Z5239,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6175 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7012,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z573,Z4800,Z573,Z573⟩,⟨Z1736,(R Z5471 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2623 113),Z6482,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R (R Z7213 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4931 u76 76),Z811,Z811⟩,⟨Z1977,(R Z5766 u100 100),Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6728,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3647,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R Z7535 u88 88),(R u65 Z22 65)⟩,⟨Z940,(R Z4989 u76 76),Z940,Z940⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5823,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R Z2882 u40 40),(R Z6754 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3881,Z7747,(R (R Z191 u76 76) u100 100)⟩,⟨Z1148,(R (R Z5135 u78 78) u93 93),Z1148,Z1148⟩,⟨Z2300,(R Z6035 u82 82),Z2300,Z2300⟩,⟨Z3073,(R Z6884 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z400 u88 88),(R Z4576 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5274 u100 100),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4861 u100 100),Z689,Z689⟩,⟨Z1809,(R Z5591 u93 93),Z1809,Z1809⟩,⟨Z2678,Z6590,Z2678,Z2678⟩,⟨Z3500,(R Z7269 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7563 u88 88),(R u1 Z39 1)⟩,⟨Z972,(R (R (R Z5020 u76 76) u100 100) u126 126),Z972,Z972⟩,⟨Z2121,Z5854,Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R Z6793 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4045 u126 126),(R (R Z7788 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u32 Z1199 32),(R Z5176 u78 78),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2345,Z6090,Z2345,Z2345⟩,⟨Z3119,(R Z6914 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z455,(R (R Z4739 u76 76) u93 93),Z455,Z455⟩,⟨Z1465,(R Z5302 u126 126),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6354 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7147 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4890,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1874 38),(R Z5637 u126 126),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2707 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R Z7316 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R (R Z7624 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z988,(R (R Z5050 u76 76) u126 126),Z988,Z988⟩,⟨Z2155,(R Z5872 u126 126),Z2155,Z2155⟩,⟨Z2979,Z6820,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),(R Z4174 u78 78),(R (R Z7834 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u90 Z1317 90),(R Z5210 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2363 38),Z6138,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,Z6974,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),Z4769,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5442 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7185 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4914 u76 76) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1930 38),(R Z5689 u93 93),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z6694,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3617,Z7397,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z7665,Z141⟩,⟨(R Z1046 u22 22),(R Z5070 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2185 u108 108),Z5990,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3025 63),Z6859,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R Z4322 u93 93),Z353,Z353⟩,⟨(R Z1364 u31 31),Z5244,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7023,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4806,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5488,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6539,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4936 u76 76) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5772 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3654,(R Z7502 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,(R Z7544 u88 88),(R u65 Z26 65)⟩,⟨Z950,(R (R Z4995 u76 76) u93 93),Z950,Z950⟩,⟨Z2087,Z5835,Z2087,Z2087⟩,⟨Z2886,(R Z6761 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R (R Z7761 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1167,(R (R Z5151 u78 78) u100 100),Z1167,Z1167⟩,⟨Z2327,Z6054,Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z6893,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4580 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z5288,Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6311,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7086 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4865 u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1815 u100 100),(R Z5611 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,Z6607,Z2686,Z2686⟩,⟨Z3510,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z7568,(R u1 Z43 1)⟩,⟨Z976,(R Z5034 u76 76),Z976,Z976⟩,⟨Z2133,(R Z5859 u126 126),Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R Z6800 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R Z4062 u76 76),Z7792,Z247⟩,⟨Z1235,(R Z5181 u78 78),Z1235,Z1235⟩,⟨(R u38 Z2350 38),Z6098,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3123 u108 108),(R (R Z6941 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z472,(R Z4747 u76 76),Z472,Z472⟩,⟨(R (R Z1471 u30 30) u31 31),Z5307,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2544 49),(R Z6370 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7163 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4898,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1891,Z5647,Z1891,Z1891⟩,⟨(R u113 Z2727 113),Z6666,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3579,(R (R Z7327 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,Z7630,(R u1 Z104 1)⟩,⟨Z1004,(R Z5054 u76 76),Z1004,Z1004⟩,⟨Z2167,(R (R Z5935 u44 44) u108 108),Z2167,Z2167⟩,⟨(R Z2991 u26 26),Z6827,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4202,(R (R Z7844 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u90 Z1324 90),Z5216,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2367,(R (R Z6150 u44 44) u108 108),Z2367,Z2367⟩,⟨(R Z3202 u30 30),Z6993,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4776,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5451 u93 93),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z7202 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4919 u76 76) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),(R Z5700 u93 93),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2783 86),Z6710,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3632,(R (R Z7448 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z156,Z3863,(R (R Z7679 u44 44) u108 108),Z156⟩,⟨(R u86 Z1059 86),(R (R Z5090 u78 78) u93 93),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6871,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,Z4358,Z365,Z365⟩,⟨Z1371,(R Z5250 u93 93),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6202 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4810,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1770,(R Z5493 u126 126),Z1770,Z1770⟩,⟨Z2647,Z6555,Z2647,Z2647⟩,⟨Z3460,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4959 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 Z2010 104),(R (R Z5778 u100 100) u126 126),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40924 ok40924)
