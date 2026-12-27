import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007711) (lf 1098993770618060882) (lf 57349)) (node (lf 103914386137229) (lf 1135014318951071772) (lf 9002983976757023670310) (lf 103914386137229)) (node (lf 35738222026781) (lf 1117009266021957656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 891817738707189768) (lf 1827035) (lf 1827035))) (node (node (lf 9731907719) (lf 3227943) (lf 738667309266403340) (lf 9731907719)) (node (lf 10773348921001831055364) (lf 1116999922857476160) (lf 972888576092618808) (lf 10773348921001831055364)) (node (lf 1769670) (lf 8855220874082240544808) (lf 1769670) (lf 1769670)) (node (lf 1108016365720617126) (lf 105013293416468) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5435957261) (lf 3424599) (lf 765693305077186580) (lf 5435957261)) (node (lf 352269) (lf 7084252365015470014480) (lf 9003074076237361938520) (lf 352269)) (node (lf 12470512453668972421186) (lf 8855419035764380090414) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175186156) (lf 122606687420454) (lf 16175186156) (lf 16175186156))) (node (node (lf 14429905047) (lf 119859854393379) (lf 846766894463025188) (lf 14429905047)) (node (lf 102816619585683) (lf 9150566924451595370512) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 1080980472626806862) (lf 15101272279) (lf 15101272279)) (node (lf 66528440295481) (lf 1004418178241675324) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1138823) (lf 8658034785) (lf 134148204068927) (lf 1138823)) (node (lf 188431) (lf 878301994572759086) (lf 8117414162626811232298) (lf 188431)) (node (lf 16980123837) (lf 9298275989428408090648) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 860277698176778252) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3178809) (lf 7305676342096147333132) (lf 2885787659)) (node (lf 127005875314855) (lf 119860995842138) (lf 1099008059235991608) (lf 127005875314855)) (node (lf 13893197963) (lf 8043708250025619996712) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 1004406082002976804) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3440993) (lf 8117414150532183326740) (lf 5570453523)) (node (lf 7315169293) (lf 9150341744470226436112) (lf 7315169293) (lf 7315169293)) (node (lf 8929188018558074372242) (lf 8265006136212335362102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 1004421475568648234) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 864770297789153296) (lf 909817291662245924) (lf 84122774184073)) (node (lf 134153036513444) (lf 8855139800492854706200) (lf 134153036513444) (lf 134153036513444)) (node (lf 67626206978131) (lf 1117010369560117334) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905708437720) (lf 14965932100) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 738665112659066888) (lf 4630618117)) (node (lf 1826959) (lf 864791194952532022) (lf 9002983978956046925866) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 7084369465202851627036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 972882532268441612) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3178821) (lf 1098955282677432332) (lf 1155085)) (node (lf 31338833174537) (lf 1008926174237950042) (lf 972880880585080892) (lf 31338833174537)) (node (lf 129757137682572) (lf 7084369475098456277038) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104396091621) (lf 1004421475165995044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1243008891927830546) (lf 3285391) (lf 747687701855387684) (lf 1243008891927830546)) (node (lf 8781505959233624260750) (lf 8855256889685120040976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 1008922877246570554) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549875) (lf 1004423675128807474) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959644171) (lf 878297595049787416) (lf 8707854084876131860516) (lf 3959644171)) (node (lf 1107989974220161174) (lf 954858788715085848) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 9298167937122211463254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 909835982755938374) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 990866690986868744) (lf 4764917767)) (node (lf 10805780625) (lf 1008913531397734458) (lf 972875383026942002) (lf 10805780625)) (node (lf 1459221259480481796) (lf 1008922875233304604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443613413) (lf 1004396185324437524) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301723147) (lf 3293515) (lf 972854492306014220) (lf 5301723147)) (node (lf 92919873962120) (lf 6198790635077291409424) (lf 129749620686916) (lf 92919873962120)) (node (lf 999912930287337614) (lf 8855301942174068244526) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 3219847) (lf 9002776810074652622884) (lf 117108525670533)) (node (lf 4362412049) (lf 9298023783451228373008) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571270) (lf 8855401031261475225664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 118753161895992) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 783715955829489692) (lf 91266444886054) (lf 51129237069837)) (node (lf 33539064487963) (lf 7600923333064909127704) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218709) (lf 860268901815189512) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672121417788) (lf 1004423676739420234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 548869) (lf 2056415) (lf 122610042863704) (lf 548869)) (node (lf 6936696433977169445004) (lf 864783498371137576) (lf 846770192461004842) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 8855401009271242670104) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800657) (lf 1004418174752014344) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 92918464454789) (lf 3178801) (lf 7969732107153134878732) (lf 92918464454789)) (node (lf 1026913085091496068) (lf 116562058567758) (lf 6979977272) (lf 1026913085091496068)) (node (lf 14497136776) (lf 8855256902879259574312) (lf 14497136776) (lf 14497136776)) (node (lf 13282196226605860044900) (lf 1099000914557960212) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 79724190736521) (lf 3227993) (lf 7969795161945964691476) (lf 79724190736521)) (node (lf 7315218469) (lf 8264843985735028801552) (lf 7315218469) (lf 7315218469)) (node (lf 102158438020456222074355730) (lf 9298167915131978907694) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974508) (lf 1099000915765919782) (lf 1974508) (lf 1974508))) (node (node (lf 18143619751945) (lf 734172510832263184) (lf 7748479277853414228004) (lf 18143619751945)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272277) (lf 9150548944137946316878) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 105015977771068) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3162371) (lf 1099008064269221996) (lf 1335435)) (node (lf 1319063) (lf 927848737299611694) (lf 972870983906525226) (lf 1319063)) (node (lf 1564735) (lf 8855193845887406506012) (lf 1564735) (lf 1564735)) (node (lf 876579) (lf 860280996711710732) (lf 876579) (lf 876579))) (node (node (lf 2885902347) (lf 3326265) (lf 8707628891700623392780) (lf 2885902347)) (node (lf 8486322024707362447522) (lf 123159530987616) (lf 945859281344299068) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 1008922876038610984) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 891817740586237988) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3539297) (lf 972858889278619668) (lf 14161191059)) (node (lf 3154436111) (lf 7084333429808762830864) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 954876382914658358) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315699) (lf 1062954526829281322) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307817394313) (lf 116561319952400) (lf 990882084149657636) (lf 119307817394313)) (node (lf 1499191) (lf 6715371531134182948888) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1117012568583372890) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 122610042732612) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 747672311913824264) (lf 9463472261)) (node (lf 2214830097) (lf 963877534855512118) (lf 97861098733618) (lf 2214830097)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 76972794044428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3293509) (lf 846753701128798220) (lf 9731940491)) (node (lf 2751766537) (lf 1117012567442522202) (lf 1062952873401057340) (lf 2751766537)) (node (lf 61028331806795) (lf 9150404811357684154414) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399416036) (lf 105014367158308) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321931657363) (lf 3506545) (lf 747687705076613156) (lf 86321931657363)) (node (lf 925743) (lf 7600896307069098344464) (lf 925743) (lf 925743)) (node (lf 65426915254355) (lf 954876383585747008) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980582645) (lf 1098976173398679602) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361547) (lf 927848735823216664) (lf 765703199876530214) (lf 10537361547)) (node (lf 35737953558553) (lf 9297942723055982067736) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 9150666044325327929434) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1004421477447696454) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 6051198665889813790732) (lf 11208302727)) (node (lf 15100813457) (lf 927848738507571264) (lf 103358656905272) (lf 15100813457)) (node (lf 56630687883271) (lf 8043744272225569259548) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 860290892853379092) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3490127) (lf 1098955282677825548) (lf 9731956871)) (node (lf 1400875) (lf 7084234350616960499728) (lf 990910671452045392) (lf 1400875)) (node (lf 62128917192783) (lf 8855364992568851546158) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 860290894061338662) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910023) (lf 3416479) (lf 801730900605157412) (lf 1677910023)) (node (lf 11216124835161132302352) (lf 9298086833846011674640) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9076798001593970114710) (lf 8855419045659984740416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 122610311200824) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 864776894657355804) (lf 7969840207837843128358) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 8265006119719660945432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 860278797419986952) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 1098989367538212938) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 155659) (lf 1958111) (lf 1098997069152944216) (lf 155659)) (node (lf 8117414155484147122316) (lf 981891932425502760) (lf 93463857528874) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 8855419023669752184856) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095471648) (lf 74773770788872) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11342520453) (lf 3195187) (lf 6272640659568023879692) (lf 11342520453)) (node (lf 56628540137479) (lf 1008919579315667022) (lf 990910671452045368) (lf 56628540137479)) (node (lf 50033081278475) (lf 7600923341861002149928) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044840) (lf 1004396186398179364) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 79724123619464) (lf 3391835) (lf 81369229623316) (lf 79724123619464)) (node (lf 499749) (lf 6420223621556246741008) (lf 499749) (lf 499749)) (node (lf 133605361361107) (lf 7084387493895012302902) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 1004406082405629994) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092911641) (lf 783715955024183312) (lf 9002857874867945439268) (lf 48932092911641)) (node (lf 12013838485) (lf 6420169582758764707864) (lf 12013838485) (lf 12013838485)) (node (lf 136903762026649) (lf 8855446074954330406990) (lf 136903762026649) (lf 136903762026649)) (node (lf 70926620893241) (lf 1098983325056270396) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 630578718380752904) (lf 7158066364012550996100)) (node (lf 1269911) (lf 1008901984982138926) (lf 891806191687614506) (lf 1269911)) (node (lf 516143) (lf 7600842270470639566876) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1004406080392364044) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3522875) (lf 801717706465624076) (lf 10403029131)) (node (lf 1384489) (lf 138552693776508) (lf 1062952873400762428) (lf 1384489)) (node (lf 15906611403) (lf 8855401018067335692328) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 1004413778584485924) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161240211) (lf 3309923) (lf 81370840432660) (lf 14161240211)) (node (lf 91277957943849737030778894) (lf 8264925050528321617936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319253) (lf 9298239977124063477814) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 1004406082942500914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 972861642219094152) (lf 1080953530431176720) (lf 7969939285930133831716) (lf 972861642219094152)) (node (lf 65424633258023) (lf 8043537104443686584344) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1135030265627770976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 6980100164) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 846751500763332616) (lf 11074117765)) (node (lf 4362346521) (lf 1080971125167358006) (lf 7969840214434912895026) (lf 4362346521)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1098983321835044876) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537279629) (lf 3227975) (lf 972854491232108556) (lf 10537279629)) (node (lf 57727112224777) (lf 1117015860944044099) (lf 111056043720772) (lf 57727112224777)) (node (lf 61028197556295) (lf 8264979110216524578862) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 1062939679261450276) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670547) (lf 3309941) (lf 765702101170208804) (lf 117108525670547)) (node (lf 7583834159) (lf 9297996761853464100880) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215052822) (lf 9150512907644345892928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 103360468844600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111123) (lf 981891931351760920) (lf 8707628905994274553894) (lf 14698111123)) (node (lf 66524279136281) (lf 8264961083723387158552) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 9298276037806919712880) (lf 15101305051) (lf 15101305051)) (node (lf 70926889492573) (lf 1062958370959122502) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 7969660049559096819724) (lf 11208417415)) (node (lf 319523) (lf 963877535526600768) (lf 103361072824376) (lf 319523)) (node (lf 14430101703) (lf 9150666010240467468316) (lf 14430101703) (lf 14430101703)) (node (lf 7449927751) (lf 122605479165972) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892706443) (lf 3260753) (lf 7969732111551181389844) (lf 13892706443)) (node (lf 129204361715851) (lf 8264825971336519286800) (lf 1062970465587003472) (lf 129204361715851)) (node (lf 1513271053890756686) (lf 1008922876441264174) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211049) (lf 1004411579695415334) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268893331) (lf 3383707) (lf 909817289648832548) (lf 10268893331)) (node (lf 11289920813158002606098) (lf 1080980468466057232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 9150593972437638709312) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 134153237332024) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 927848736091652124) (lf 9002857875967457067046) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 954876380901392408) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 1004400582565707784) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 122610311200848) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138821) (lf 8658067569) (lf 1099000919389798492) (lf 1138821)) (node (lf 516129) (lf 1080956277062393896) (lf 1062942977796014122) (lf 516129)) (node (lf 12685107357) (lf 9150593950447406153752) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764448) (lf 1098953083654496264) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11342651529) (lf 3359031) (lf 8707610877302113878028) (lf 11342651529)) (node (lf 100617059377319) (lf 1117005970372755534) (lf 120953259130936) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 8265006128515753967656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 122606552809508) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3277149) (lf 7305757411287486660628) (lf 1204243)) (node (lf 892989) (lf 7600815242275805528080) (lf 892989) (lf 892989)) (node (lf 120410953375891) (lf 7600923349557583544374) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 1004411579963850794) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054252200188107210772) (lf 837759150552727568) (lf 1062939679261229092) (lf 84628054252200188107210772)) (node (lf 16443220133) (lf 954848893110288408) (lf 16443220133) (lf 16443220133)) (node (lf 16711884953) (lf 9298239990318203011150) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 122608834625604) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 6272631650169745866760) (lf 2483101701)) (node (lf 1237135) (lf 1116988376039227438) (lf 93465468338218) (lf 1237135)) (node (lf 1564847) (lf 8264925057125391384604) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1004411577950584844) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3440961) (lf 76971183112204) (lf 13624270987)) (node (lf 57727112241189) (lf 1080981569252753494) (lf 972880879511273532) (lf 57727112241189)) (node (lf 15839494346) (lf 9150593959243499175976) (lf 15839494346) (lf 15839494346)) (node (lf 13429788193594314408036) (lf 1004418176631062564) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944596496403) (lf 3260777) (lf 9002983966861419020308) (lf 15944596496403)) (node (lf 855780147877691534) (lf 6863008529720864587792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 9150449853951027707962) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 122607492530226) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378259) (lf 1134996725959720976) (lf 972867686445547556) (lf 1946378259)) (node (lf 135801968418983) (lf 6715398552731947221016) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 129757338239044) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 846751503716155400) (lf 2617319431)) (node (lf 10805813401) (lf 878307492936286266) (lf 97863514751026) (lf 10805813401)) (node (lf 178127595151426) (lf 9298023790048298139676) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315693605) (lf 1004392886789505044) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973575) (lf 3162443) (lf 972854491232206860) (lf 1140973575)) (node (lf 57728185999369) (lf 1117024662070427760) (lf 134148203872324) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 954868685796278318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1099000915631702052) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525703317) (lf 3449251) (lf 7969759141945038684196) (lf 117108525703317)) (node (lf 925737) (lf 8043645186436697161744) (lf 925737) (lf 925737)) (node (lf 119311441649815) (lf 1080980471687282752) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513108) (lf 122608834625592) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 1080971123154092056) (lf 846767993437749286) (lf 1286173)) (node (lf 66524279021593) (lf 7084387477402337886232) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 14965932095) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 945866978798223434) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9740061023700435124228) (lf 3309861) (lf 6272631652368769122316) (lf 9740061023700435124228)) (node (lf 1368227) (lf 1008913531800387648) (lf 6979878968) (lf 1368227)) (node (lf 15503777927) (lf 7084333443002902364200) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3227987) (lf 747678905762365460) (lf 9346855575561)) (node (lf 1053944578863022218) (lf 6198808649475800924176) (lf 1098993765584797778) (lf 1053944578863022218)) (node (lf 1513271053890756624) (lf 8043744282121173909550) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 70926084186193) (lf 1004418176765280294) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12282159251) (lf 3506559) (lf 990882084149461028) (lf 12282159251)) (node (lf 16308953267) (lf 8855401004873196158992) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956297240) (lf 9298276011418640646208) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2039929) (lf 1004411581171810364) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 91266445082662) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 963886878691082264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1004406080123928584) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 115455701016658) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 90117) (lf 115457138689183988937637950) (lf 1098993765584724050) (lf 90117)) (node (lf 121506572181645) (lf 783718705078321192) (lf 1062940778773151782) (lf 121506572181645)) (node (lf 68723839311931) (lf 1135023664531472408) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031))) (node (node (lf 92919001325703) (lf 3309863) (lf 7305649320498383061004) (lf 92919001325703)) (node (lf 11342749829) (lf 1135012670153392192) (lf 115454224498744) (lf 11342749829)) (node (lf 14497136776) (lf 9150368779262130241576) (lf 14497136776) (lf 14497136776)) (node (lf 66528037642343) (lf 122605479460884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3490135) (lf 8117333085738890510356) (lf 5435957257)) (node (lf 892971) (lf 7600761199080276983824) (lf 1098999263142936668) (lf 892971)) (node (lf 12470404365078690807826) (lf 9298140893534214635566) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175186156) (lf 1062954526560845862) (lf 16175186156) (lf 16175186156))) (node (node (lf 7896026202252887867526) (lf 123158389325859) (lf 7305757420083579682852) (lf 7896026202252887867526)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709622509721) (lf 1135023668155351118) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440164409) (lf 972882535489667132) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1204359) (lf 8658034753) (lf 134153237332072) (lf 1204359)) (node (lf 516111) (lf 878304193596047406) (lf 846770195413827626) (lf 516111)) (node (lf 139101174472861) (lf 6420223628153316507676) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 1004392886252634124) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3211577) (lf 765688907835981836) (lf 5033271307)) (node (lf 100617059360903) (lf 119860996104282) (lf 891816085010546748) (lf 100617059360903)) (node (lf 15772377291) (lf 8855364989270316662824) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 105014366863396) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3473761) (lf 846758100785922068) (lf 10134659219)) (node (lf 7315365901) (lf 9297915697060171284496) (lf 7315365901) (lf 7315365901)) (node (lf 8929206032956583854226) (lf 8855301946572114755638) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 1004423674591936554) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507017) (lf 878307490117713936) (lf 8707773020082839044132) (lf 119307280507017)) (node (lf 134153036513428) (lf 9150287705672744402968) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398278171) (lf 1135024768069632086) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712122584) (lf 115455096930372) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 8707601867903835865096) (lf 2483200005)) (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 8707854088174666743850) (lf 8191210140627507527822)) (node (lf 12953567420) (lf 8855256896282189807644) (lf 12953567420) (lf 12953567420)) (node (lf 1925283) (lf 972854491702034444) (lf 1925283) (lf 1925283))) (node (node (lf 1946296333) (lf 3195205) (lf 846753700323491852) (lf 1946296333)) (node (lf 57728185999399) (lf 1008926176385433690) (lf 8707836083671761879100) (lf 57728185999399)) (node (lf 15839494284) (lf 954863188238057518) (lf 15839494284) (lf 15839494284)) (node (lf 16175177957) (lf 990896932388569124) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243006692703223812) (lf 3441009) (lf 6936723459416915230756) (lf 1243006692703223812)) (node (lf 385065) (lf 9150404794865009737744) (lf 385065) (lf 385065)) (node (lf 1098999269854716052) (lf 8855446063959214129210) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16443662549) (lf 105015306682418) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107127819) (lf 878301993096364056) (lf 1062939679261524004) (lf 6107127819)) (node (lf 1107989974220062870) (lf 8264925054926368129048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 74773770665992) (lf 4765048839)) (node (lf 12953329817) (lf 1080966176089964602) (lf 9002983983354093436978) (lf 12953329817)) (node (lf 1630279) (lf 1080980469271363612) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1004400583371014164) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723143) (lf 3359055) (lf 8707836057283482812428) (lf 5301723143)) (node (lf 92919873962120) (lf 6420151563962208682000) (lf 134148204068932) (lf 92919873962120)) (node (lf 1071978770998050958) (lf 9150449847353957941294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 91263693422630) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295474325) (lf 3244411) (lf 801730897383931940) (lf 14295474325)) (node (lf 7583834153) (lf 8265069165716397735952) (lf 7583834153) (lf 7583834153)) (node (lf 8191327264458147414166) (lf 9150548936441364922432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 118760074313784) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521685) (lf 878297595318222876) (lf 1062940778772758566) (lf 51129505521685)) (node (lf 67624059232307) (lf 954868684319883288) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890928797) (lf 1004384089891045384) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 111057654505546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 90119) (lf 2023663) (lf 1062968272133914712) (lf 90119)) (node (lf 8117288054694580748428) (lf 878307491728326696) (lf 93463052222506) (lf 8117288054694580748428)) (node (lf 4362575901) (lf 9150548914451132366872) (lf 4362575901) (lf 4362575901)) (node (lf 70925010313297) (lf 1004421473286946824) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 9731907717) (lf 3309873) (lf 738667311682322444) (lf 9731907717)) (node (lf 1368103) (lf 963883583041880142) (lf 129749620490296) (lf 1368103)) (node (lf 1769608) (lf 9150404808059149271080) (lf 1769608) (lf 1769608)) (node (lf 108807751488355205487820840) (lf 860278799299035172) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 88520417976457) (lf 3277145) (lf 8117369114535909539860) (lf 88520417976457)) (node (lf 4093992973) (lf 8855139796094808195088) (lf 4093992973) (lf 4093992973)) (node (lf 120410953392339) (lf 9150666020136072118318) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 105014769418282) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 878287698908119056) (lf 7969840206738331500580) (lf 31337759285257)) (node (lf 12685041829) (lf 9150666003643397701648) (lf 12685041829) (lf 12685041829)) (node (lf 123709622493337) (lf 8265123242996786741326) (lf 123709622493337) (lf 123709622493337)) (node (lf 66528305946681) (lf 122608163815484) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1099008066416705644) (lf 1597579)) (node (lf 1319055) (lf 116561320198190) (lf 93465468239914) (lf 1319055)) (node (lf 532543) (lf 6715398554930970476572) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1004400582834143244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033385995) (lf 3359035) (lf 9002776796880513089548) (lf 5033385995)) (node (lf 8486285992611741450374) (lf 131955623329827) (lf 972880879511175228) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 1080980470076669992) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1004411579561197604) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3162467) (lf 81370840334356) (lf 12013723795)) (node (lf 7449468967) (lf 954858788178214928) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 8855364996966898057270) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1098983323848310826) (lf 16309182643) (lf 16309182643))) (node (node (lf 720660063086346376) (lf 981891930814890000) (lf 90166933454884) (lf 720660063086346376)) (node (lf 31339772796967) (lf 7084306412609045069848) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 1135026967092887642) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 120952655151172) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 8707610875103090622472) (lf 10000343173)) (node (lf 4362346525) (lf 981891933365026870) (lf 97861904039986) (lf 4362346525)) (node (lf 565315) (lf 7600923335263932383260) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 122604942589964) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 3342661) (lf 846753702739410956) (lf 10537246859)) (node (lf 7046766629) (lf 1135026965952036954) (lf 1098981670956892220) (lf 7046766629)) (node (lf 44535523139599) (lf 9297978763947629002798) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 90166933577764) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 3178869) (lf 8707610890496253411364) (lf 10268876947)) (node (lf 4362461225) (lf 8264979093723850162192) (lf 4362461225) (lf 4362461225)) (node (lf 65426781003847) (lf 8043708263219759530048) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 1099000916571226162) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550643867) (lf 116559172534296) (lf 6936741474914936373286) (lf 12550643867)) (node (lf 66524816023607) (lf 6863008534118911098904) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1004423676470984774) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 6272559594774731063308) (lf 13355786375)) (node (lf 15101075617) (lf 116561118781504) (lf 103359462211640) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 8265105201110486532124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 1004406080929234964) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3178833) (lf 9003074034455920082956) (lf 11745239183)) (node (lf 3959808043) (lf 7600743184681767469072) (lf 118754235842640) (lf 3959808043)) (node (lf 53331750412305) (lf 9150512897748741242926) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 1004406082137194534) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3506557) (lf 846766893926121508) (lf 3691192343)) (node (lf 1466419) (lf 963886878154211344) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 9150566950839874437184) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 12818645048) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 864780749122306076) (lf 8117414160427787976742) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 8855301930079440338968) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353237) (lf 1004393985495842824) (lf 16980353237) (lf 16980353237)) (node (lf 139105067049149) (lf 1099000918181838922) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 286731) (lf 1958079) (lf 1099000919121363032) (lf 286731)) (node (lf 8117414157133615890572) (lf 1008913530189774888) (lf 972870983906426922) (lf 8117414157133615890572)) (node (lf 12953559227) (lf 9150566928849641881624) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471083827036192) (lf 122604674154504) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 92919001391241) (lf 3277107) (lf 6936723446222775697420) (lf 92919001391241)) (node (lf 88859811120685952419553314) (lf 1080977167783411747) (lf 118754235842616) (lf 88859811120685952419553314)) (node (lf 12175328519692063694914) (lf 954868685393625128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860028456) (lf 860285396368900132) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 87970662170764) (lf 3440987) (lf 972858889278521364) (lf 87970662170764)) (node (lf 303117) (lf 6715371526736136437776) (lf 303117) (lf 303117)) (node (lf 120410819158163) (lf 954865387798216758) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896979) (lf 105014769516586) (lf 7986896979) (lf 7986896979))) (node (node (lf 48932092846089) (lf 878297594512916496) (lf 90165322743844) (lf 48932092846089)) (node (lf 16443138213) (lf 6862891440528599253016) (lf 16443138213) (lf 16443138213)) (node (lf 16711950553) (lf 9150593980134220103758) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 1099000917242314812) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 3293443) (lf 6936606350433440595976) (lf 1089541)) (node (lf 1269903) (lf 1008913530592428078) (lf 8707755008982864412714) (lf 1269903)) (node (lf 1581247) (lf 954858788983521308) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 105012756250636) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3350935) (lf 846753699786588172) (lf 11476770955)) (node (lf 2751782949) (lf 981902379597906006) (lf 8707755018878469062716) (lf 2751782949)) (node (lf 14832722061) (lf 9150548923247225389096) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 105014366961700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161436819) (lf 3342691) (lf 1062930883168305172) (lf 14161436819)) (node (lf 96218744414351) (lf 8855220860888101011472) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 954868686601584698) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867109) (lf 105015306387506) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 972865490711134344) (lf 1080971122617221136) (lf 945846088681275428) (lf 972865490711134344)) (node (lf 93696104730989123407855638) (lf 8264898033328603856920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1117024663211278448) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 14966128708) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 74773770469384) (lf 11074183301)) (node (lf 6509830169) (lf 1116999922186387510) (lf 8117414167024857743410) (lf 6509830169)) (node (lf 1630403) (lf 8265006121918684200988) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1098955282677751820) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246853) (lf 3260743) (lf 76972793823244) (lf 10537246853)) (node (lf 3825541129) (lf 1117015865977405536) (lf 118753162035268) (lf 3825541129)) (node (lf 43435743043599) (lf 8855274920576303972398) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 1062972118612672548) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295408787) (lf 3252619) (lf 7305676355290286866468) (lf 14295408787)) (node (lf 7583686673) (lf 7600923328666862616592) (lf 7583686673) (lf 7583686673)) (node (lf 119311441748167) (lf 9298086860234290741312) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 122608163455032) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 1008895936929988632) (lf 801731996895559718) (lf 12550627467)) (node (lf 35737953443865) (lf 8855256894083166552088) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977949) (lf 122606552866852) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 1098987168514957382) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 666609717644263436) (lf 13355901063)) (node (lf 352291) (lf 981890282822516800) (lf 1062952873400696888) (lf 352291)) (node (lf 15503843527) (lf 9298239962830412316700) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 1004411578487455764) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3293521) (lf 8117306064141126238228) (lf 11745222791)) (node (lf 837765199679471754) (lf 8855121781696298680336) (lf 129749620686928) (lf 837765199679471754)) (node (lf 1513262256791076880) (lf 1080980470479323182) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211025) (lf 1004413778718703654) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893319) (lf 3408255) (lf 90165322645540) (lf 10268893319)) (node (lf 11289920815357025861650) (lf 1117009265485086736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769369) (lf 9298167925027583557696) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 134155384815672) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736230924) (lf 116561320050716) (lf 972868784883269670) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 8265069170114444247064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9298167940976811344028) (lf 105012487716872) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 14966128720) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204357) (lf 8658067553) (lf 129755190755432) (lf 1204357)) (node (lf 778273) (lf 1080971124227833896) (lf 846770192997908522) (lf 778273)) (node (lf 16980091067) (lf 9298167903037351002136) (lf 16980091067) (lf 16980091067)) (node (lf 123709958095008) (lf 1099000913752653832) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 6198790635083801870468) (lf 3424567) (lf 765688906225369100) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 1135020368882270286) (lf 1098999263142838328) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 8855301938875533361192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 846766894127480868) (lf 7449960523) (lf 7449960523))) (node (node (lf 1812111379) (lf 3318163) (lf 7453331363877431509012) (lf 1812111379)) (node (lf 892941) (lf 954855489643282448) (lf 892941) (lf 892941)) (node (lf 133605092909203) (lf 954868686333149238) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 945860936517435434) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 837748700024881168) (lf 1098968476817063972) (lf 84628054252196339615170568)) (node (lf 16443220117) (lf 7895909108658213191704) (lf 16443220117) (lf 16443220117)) (node (lf 9150593986187843240088) (lf 981902380738756694) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905775554777) (lf 111057050353732) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 738665109437841416) (lf 4630585349)) (node (lf 1564823) (lf 1116999921649516590) (lf 1062942977796210730) (lf 1564823)) (node (lf 1581121) (lf 8855220867485170778140) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 122604942393356) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3506497) (lf 972854491232010252) (lf 11476885643)) (node (lf 3825541159) (lf 1080981571400237142) (lf 103361072988220) (lf 3825541159)) (node (lf 14765605004) (lf 9150666016837537234984) (lf 14765605004) (lf 14765605004)) (node (lf 139104396091627) (lf 972867685371600932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944596496389) (lf 3309929) (lf 1062930883168501780) (lf 15944596496389)) (node (lf 1071961176664260774) (lf 7084369458605781860368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854716114) (lf 9298023806540972556346) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641320661) (lf 1004418177570586674) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378251) (lf 1135014318145765392) (lf 8707836070477622345764) (lf 1946378251)) (node (lf 135801968320663) (lf 6862972505321892069400) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 9150566962934502342742) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 134153237332036) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 8707709954294892953608) (lf 4764803079)) (node (lf 10805813393) (lf 927848738104918074) (lf 972875381953134642) (lf 10805813393)) (node (lf 178125514752004) (lf 954876381169827868) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3195211) (lf 76972793921548) (lf 3154255887)) (node (lf 92919941079177) (lf 1135039060579942512) (lf 118754235842628) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 7896071250339426730030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235077) (lf 3506553) (lf 8117333094534983532580) (lf 117108257235077)) (node (lf 532497) (lf 8265006115321614434320) (lf 532497) (lf 532497)) (node (lf 135804116164807) (lf 1117009268706312256) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 122609103093816) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1116999920173121560) (lf 91264028966950) (lf 15944730714125)) (node (lf 11511056563710617518104) (lf 8043618169236979400728) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353243) (lf 118760074371160) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 972888583004946506) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 6567779557548658819084) (lf 9740061028098481635332)) (node (lf 1400995) (lf 1080969474624847936) (lf 129749620391992) (lf 1400995)) (node (lf 127008023109831) (lf 7600842277067709333544) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 972882532805312532) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957263) (lf 3277139) (lf 7969741118750436147220) (lf 5435957263)) (node (lf 8633913991695749628042) (lf 6420169578360718196752) (lf 990910672257384536) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 1004421475300212774) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642899) (lf 3539327) (lf 90166933258276) (lf 14429642899)) (node (lf 12550824083) (lf 9150548910053085855760) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 963886882314960974) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 1004413780195098684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914654638221) (lf 1080953531236483100) (lf 1062940778772955174) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 981901277200597016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 105012487815176) (lf 778327) (lf 778327)) (node (lf 1139548160517701820) (lf 122609640210514) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 155653) (lf 2056439) (lf 1099000918718709842) (lf 155653)) (node (lf 121508719730837) (lf 878297596123529256) (lf 1098969576328986662) (lf 121508719730837)) (node (lf 4094124061) (lf 8043744270026546003992) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 909801897895477256) (lf 1827023) (lf 1827023))) (node (node (lf 11342520455) (lf 3326247) (lf 7453223273088327909388) (lf 11342520455)) (node (lf 15369314469) (lf 1135014321366990912) (lf 118753162035256) (lf 15369314469)) (node (lf 1622152) (lf 9297942731852075089960) (lf 1622152) (lf 1622152)) (node (lf 66528037642341) (lf 1062972117538930708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3539287) (lf 765693307493105684) (lf 5436088337)) (node (lf 4093992997) (lf 954848892573417488) (lf 1099008059235991656) (lf 4093992997)) (node (lf 12470512451469747699730) (lf 8855446057362144362542) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175186156) (lf 1062972118746890278) (lf 16175186156) (lf 16175186156))) (node (node (lf 1253401) (lf 138551552344099) (lf 7453331372673524531236) (lf 1253401)) (node (lf 133602945163411) (lf 8855446040869469945872) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885015) (lf 8043744299713359953998) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122665) (lf 1004421476776607804) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597575) (lf 8657969249) (lf 134148204068959) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 864786796906020910) (lf 8707709972986590625834) (lf 86441664369572614215221262)) (node (lf 16980091037) (lf 7084306414808068325404) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 860278797688422412) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3277113) (lf 7969759128750899150860) (lf 2885804043)) (node (lf 127005875364007) (lf 123159530176547) (lf 909830483788464188) (lf 127005875364007)) (node (lf 14698504331) (lf 963886879764824104) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 90166329376804) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3490145) (lf 8707709960891962720276) (lf 10403094675)) (node (lf 1433647) (lf 6715398548333900709904) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 9150449851752004452406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 105014769811498) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954912905) (lf 927831143100301328) (lf 945846087204864036) (lf 88520954912905)) (node (lf 134152365310100) (lf 9297861658262689251352) (lf 134152365310100) (lf 134152365310100)) (node (lf 67626206978123) (lf 1008926177526284378) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712106200) (lf 122609640030276) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 747672308692598792) (lf 4630683653)) (node (lf 1318945) (lf 927848737836482614) (lf 1062942977796407338) (lf 1318945)) (node (lf 106115624304800) (lf 7084387479601361141788) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 1004421473555382284) (lf 1990851) (lf 1990851))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 7305757406889440149516) (lf 9887580933094851559428)) (node (lf 57727112241161) (lf 1080983768276009050) (lf 9002983988851651575868) (lf 57727112241161)) (node (lf 1695823) (lf 8264961095818015064110) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1004423674189283364) (lf 16980517101) (lf 16980517101))) (node (node (lf 1243008891726479364) (lf 3457393) (lf 747687703466000420) (lf 1243008891726479364)) (node (lf 532527) (lf 9297978747454954586128) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 9150666026733141884986) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 122607492726834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107389979) (lf 878304192119652376) (lf 1098968476817358884) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 8855220865286147522584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 8855446081551400173658) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 122608834707526) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 1062924286098538504) (lf 9597689991)) (node (lf 15100813465) (lf 1116999922454822970) (lf 1062947375842918450) (lf 15100813465)) (node (lf 56630687948871) (lf 1117009266290393116) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 122605479067668) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3408207) (lf 9002983962463372509196) (lf 5301985295)) (node (lf 11342758024) (lf 6715299469142098378768) (lf 1098987168514834502) (lf 11342758024)) (node (lf 1071978770998018190) (lf 9298023799943902789678) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 105014500982822) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 6936777502612443775012) (lf 7822122132367603810436)) (node (lf 7583637521) (lf 8855364976076177129488) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061571222) (lf 9298122889031309770816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 118753631862840) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 878301993364799516) (lf 1098969576328593446) (lf 33537050976269)) (node (lf 67623924949019) (lf 7896071238244798824472) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980386013) (lf 860277697908342792) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 122609103339594) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 155655) (lf 2023647) (lf 1062968266563772504) (lf 155655)) (node (lf 8117414157133615939732) (lf 927848736896958504) (lf 891806189405798442) (lf 8117414157133615939732)) (node (lf 8389140541) (lf 9298122867041077215256) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537232) (lf 1004423672310235144) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 92919001325701) (lf 3326257) (lf 8707601870102859120652) (lf 92919001325701)) (node (lf 30239724216359) (lf 981897981551394894) (lf 134148203872312) (lf 30239724216359)) (node (lf 1663051) (lf 7084387486198430908456) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 1004393987374891044) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 720655664502898824) (lf 3293529) (lf 801722104512135188) (lf 720655664502898824)) (node (lf 7315365931) (lf 9150287701274697891856) (lf 7315365931) (lf 7315365931)) (node (lf 133605092925651) (lf 9298239972726016966702) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 122606955462698) (lf 8255348851) (lf 8255348851))) (node (node (lf 48929945329673) (lf 756694357259911184) (lf 846766896878944292) (lf 48929945329673)) (node (lf 12685041813) (lf 9298239956233342550032) (lf 12685041813) (lf 12685041813)) (node (lf 16711885013) (lf 8855419053356566134862) (lf 16711885013) (lf 16711885013)) (node (lf 70926621024345) (lf 1062954528037240892) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1335443) (lf 3219847) (lf 6051162634893771505672) (lf 1335443)) (node (lf 1564833) (lf 963877534318641198) (lf 1062942977796112426) (lf 1564833)) (node (lf 516155) (lf 6862972507520915324956) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 122604942196748) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3391803) (lf 801717704049704972) (lf 5033517067)) (node (lf 8486322021408760414342) (lf 131955624009840) (lf 990895278289092668) (lf 8486322021408760414342)) (node (lf 129206509461643) (lf 1117009267095699496) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 909832139095752740) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3195235) (lf 1062930883168206868) (lf 14161207443)) (node (lf 61026049810471) (lf 7895990169053459496976) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 8855446061760190873654) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 1099000916034355242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969714099905612644488) (lf 1008895936393117712) (lf 1062939679261327396) (lf 7969714099905612644488)) (node (lf 31339772796951) (lf 954855490180153368) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 1080987070099226720) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 122610311200836) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 6936741458422261956616) (lf 11074084997)) (node (lf 6509830173) (lf 1008913531129298998) (lf 972875381952938034) (lf 6509830173)) (node (lf 581699) (lf 954868684588318748) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1062954524816015372) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3162439) (lf 8707709956493916209164) (lf 86321394720901)) (node (lf 31338833158153) (lf 1080987066810892384) (lf 9003074060844199149628) (lf 31338833158153)) (node (lf 61028331806791) (lf 7084387489496965791790) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 122606553202724) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235091) (lf 3195253) (lf 765702100364902436) (lf 117108257235091)) (node (lf 7583686697) (lf 8855274904083629555728) (lf 7583686697) (lf 7583686697)) (node (lf 47834326425623) (lf 8265069192104676802624) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114405) (lf 103358321360952) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698127515) (lf 116561320017944) (lf 7969759143044550311974) (lf 14698127515)) (node (lf 31339772715033) (lf 7084369463003828371480) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846489067610) (lf 9150666047623862812768) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084829) (lf 108864469794886) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 666609714423037964) (lf 11208351879)) (node (lf 8265006124671490523280) (lf 116561320345664) (lf 972880879511109688) (lf 8265006124671490523280)) (node (lf 12027736546106338197510) (lf 8265123215508996046876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 105013293121556) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892722831) (lf 3211601) (lf 6272631656766815633428) (lf 13892722831)) (node (lf 102816082649227) (lf 954846693550129168) (lf 1062968266563715152) (lf 102816082649227)) (node (lf 62127843434513) (lf 9298086850338686091310) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 105014501081126) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3539325) (lf 90164517339172) (lf 5838675991)) (node (lf 11289668611578869858322) (lf 981901276663726096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 9298140903429819285568) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 14966128696) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 864776894858919964) (lf 846767996390572070) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 9150449835259330035736) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 860280996443275272) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 122609640030288) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1126035162746568894) (lf 122610311299164) (lf 77978150488493595035746308)) (node (lf 270363) (lf 1080956277062172707) (lf 990885382684344362) (lf 270363)) (node (lf 106115557187741) (lf 9298140881439586730008) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890961569) (lf 1062972116733624328) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10268844169) (lf 3309875) (lf 7969741114352389636108) (lf 10268844169)) (node (lf 88859811084653856798556166) (lf 1080977171206242382) (lf 1062968266563715128) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 7896071247040891846696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 1004400584444756004) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170760) (lf 3490139) (lf 81370840236052) (lf 87970662170760)) (node (lf 892965) (lf 6862945479326081286160) (lf 892965) (lf 892965)) (node (lf 133604958691475) (lf 8855274924974350483510) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255332435) (lf 93464864260138) (lf 8255332435) (lf 8255332435))) (node (node (lf 84626873552489231146975240) (lf 878301992559493136) (lf 972867685371641892) (lf 84626873552489231146975240)) (node (lf 16443138197) (lf 7084252369413516525592) (lf 16443138197) (lf 16443138197)) (node (lf 15101272217) (lf 9298167932724164952142) (lf 15101272217) (lf 15101272217)) (node (lf 113643749955258445950943320) (lf 108864469516356) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8707493781512778776584) (lf 872488965)) (node (lf 1564827) (lf 1080959579020197934) (lf 9002902914162754109482) (lf 1564827)) (node (lf 1564859) (lf 7895990175650529263644) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 76972189843468) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3375425) (lf 76970377805836) (lf 13624254603)) (node (lf 31338833174565) (lf 1008923975214694486) (lf 8117477222917199183932) (lf 31338833174565)) (node (lf 15906463885) (lf 8855419032465845207080) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 122606553006116) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 8117513229723985657876) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 9150368766067990708240) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237781) (lf 8265006138411358617658) (lf 121510599237781) (lf 121510599237781)) (node (lf 1675405039932162148) (lf 122607492431922) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 972865490711117960) (lf 1116982327450206224) (lf 8707809048879858073636) (lf 972865490711117960)) (node (lf 93696104730989123407757334) (lf 8855193843688383250456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1135039061720793200) (lf 138003542139083) (lf 138003542139083)) (node (lf 114248065300118170422165562) (lf 129755190755396) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1062924286098341896) (lf 1006706695)) (node (lf 6509830161) (lf 1135014320695902262) (lf 846774593460338738) (lf 6509830161)) (node (lf 1663171) (lf 8855301932278463594524) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1099000914021089292) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3293511) (lf 1062926485121695756) (lf 702640716170477700)) (node (lf 7046897705) (lf 1135030264486920288) (lf 6979977284) (lf 7046897705)) (node (lf 61028197556239) (lf 9150422825756193669166) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449927759) (lf 1098983323445657636) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321931657349) (lf 3375481) (lf 7453250307880231714852) (lf 86321931657349)) (node (lf 532521) (lf 954868683783012368) (lf 532521) (lf 532521)) (node (lf 135804250415315) (lf 981901279884951616) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 12818350136) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698111115) (lf 1008913529116033048) (lf 7969795171841569341478) (lf 14698111115)) (node (lf 66524816023593) (lf 9150404799263056248856) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853205) (lf 122606687084582) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366077) (lf 1099000917913403462) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8707529812508821061644) (lf 13356032135)) (node (lf 417827) (lf 981891934036115520) (lf 5369266232) (lf 417827)) (node (lf 15503909063) (lf 6715398561528040243240) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892968591) (lf 3162451) (lf 738671709728833556) (lf 13892968591)) (node (lf 1053944579064422562) (lf 9150269686876188377104) (lf 134148204068944) (lf 1053944579064422562)) (node (lf 1513271052884099088) (lf 1117009267498352686) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 105014501179430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282175639) (lf 3441023) (lf 945846087204667428) (lf 12282175639)) (node (lf 12550856883) (lf 1135023663994601488) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297302) (lf 9150666030031676768320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 105015977476156) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 963877533110681628) (lf 91266444984358) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 8855364980474223640600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 122604673761288) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 134155384815696) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 8658067521) (lf 129749620686943) (lf 1335429)) (node (lf 221199) (lf 1116999921246863400) (lf 846770193803214890) (lf 221199)) (node (lf 139100906021021) (lf 9150666008041444212760) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958062240) (lf 860268902083624972) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1138699) (lf 3506487) (lf 6936741460621285212172) (lf 1138699)) (node (lf 127005338443943) (lf 117661972848726) (lf 129749620686904) (lf 127005338443943)) (node (lf 14698537163) (lf 9150449844055423057960) (lf 14698537163) (lf 14698537163)) (node (lf 7449960491) (lf 860290893927120932) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3375457) (lf 7748479269057321205780) (lf 3422724115)) (node (lf 4093943821) (lf 8264898028930557345808) (lf 4093943821) (lf 4093943821)) (node (lf 8929206034056162730178) (lf 7896071254737473241142) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 1004418177033715754) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210760) (lf 878304191582781456) (lf 8707755005684329529380) (lf 84628054252200188107210760)) (node (lf 16443023509) (lf 8043483061248158040088) (lf 16443023509) (lf 16443023509)) (node (lf 1794139) (lf 1008923978503028822) (lf 1794139) (lf 1794139)) (node (lf 136905708437720) (lf 122609103093828) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 6936714436824497684488) (lf 1409392645)) (node (lf 1826967) (lf 1135002774548742190) (lf 972870984980430890) (lf 1826967)) (node (lf 4362575929) (lf 9150368772665060474908) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3522881) (lf 76972793724940) (lf 13624500363)) (node (lf 2751782921) (lf 1117010368419266646) (lf 1062952873400860732) (lf 2751782921)) (node (lf 15839346828) (lf 9298239969427482083368) (lf 15839346828) (lf 15839346828)) (node (lf 16175177963) (lf 972882533879054372) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182728842672787832836) (lf 3342697) (lf 1098959680724336660) (lf 10182728842672787832836)) (node (lf 1071961176664260750) (lf 7600878292670588829712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679573217428) (lf 8855364999165921312826) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114419) (lf 972882534818578482) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959660571) (lf 878287699444989976) (lf 9002983975657512042532) (lf 3959660571)) (node (lf 855784546461073558) (lf 7084333434206809341976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 8855446079352376918102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 134148203995204) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 74772159954952) (lf 2617368583)) (node (lf 12953329821) (lf 116561320296506) (lf 97863514849330) (lf 12953329821)) (node (lf 1459221259480481796) (lf 963886878959517724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564517) (lf 1004393986301149204) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3244363) (lf 1062926485121794060) (lf 5301739535)) (node (lf 92919873962120) (lf 1135043458626453624) (lf 1062968266563715140) (lf 92919873962120)) (node (lf 100949364644899552838074382) (lf 8043645202929371578414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 1004396186532397094) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295441557) (lf 3539321) (lf 765702103586127908) (lf 14295441557)) (node (lf 925761) (lf 8855301925681393827856) (lf 925761) (lf 925761)) (node (lf 118211661586583) (lf 1135023667215827008) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 14965932088) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025429) (lf 1135014318682636312) (lf 91264834273318) (lf 33537051025429)) (node (lf 1531963) (lf 8855274908481676066840) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 14966128703) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 972888576562495562) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740061028098951421956) (lf 3162407) (lf 738667308461096972) (lf 9740061028098951421956)) (node (lf 1466531) (lf 1080971125838446656) (lf 134148203774008) (lf 1466531)) (node (lf 8486466157489704943750) (lf 954858789788827688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1004421474092253204) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 3293523) (lf 747678908983590932) (lf 1140957193)) (node (lf 352293) (lf 6715317483540607893520) (lf 1062968266563846232) (lf 352293)) (node (lf 63228026216531) (lf 8855401021365870575662) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584161873) (lf 1004423674323501094) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159239) (lf 107212852977692) (lf 1062939679261130788) (lf 12282159239)) (node (lf 16308986035) (lf 8265123208911926280208) (lf 16308986035) (lf 16308986035)) (node (lf 136903762043093) (lf 981901280824475726) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528440393817) (lf 122608163618876) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506840682637) (lf 1080971123422527516) (lf 972868785957175334) (lf 121506840682637)) (node (lf 1548349) (lf 1008922874964869144) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 74773166587912) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 1062964968028889170) (lf 1139544861982818492) (lf 1139544861982818492)))))) (node (node (node (node (node (lf 286725) (lf 2056431) (lf 118760074444888) (lf 286725)) (node (lf 121508719730829) (lf 878301994170105896) (lf 801734199140040746) (lf 121508719730829)) (node (lf 8389107771) (lf 8265105198911463276568) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 122604673957896) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3359023) (lf 738667310071709708) (lf 84122371432581)) (node (lf 15369281669) (lf 116562057609251) (lf 120952453726264) (lf 15369281669)) (node (lf 14497136776) (lf 7084369471799921393704) (lf 14497136776) (lf 14497136776)) (node (lf 66528037642281) (lf 1098959680724262932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3211609) (lf 8707628896098669903892) (lf 82209907356971112272592904)) (node (lf 2885984269) (lf 7895909104260166680592) (lf 2885984269) (lf 2885984269)) (node (lf 12470512453668770955282) (lf 9150593962542034059310) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974510) (lf 1098983323579875366) (lf 1974510) (lf 1974510))) (node (node (lf 48932092846103) (lf 878285499884830736) (lf 846766895268331556) (lf 48932092846103)) (node (lf 133603213598867) (lf 9150593946049359642640) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384921) (lf 8265105228598277226574) (lf 14564384921) (lf 14564384921)) (node (lf 66528306077785) (lf 1004423675799896124) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1204363) (lf 8657838145) (lf 134155384815720) (lf 1204363)) (node (lf 1319067) (lf 878307492130979886) (lf 9002857878166480322602) (lf 1319067)) (node (lf 1135012671898730652) (lf 954855490448588828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 1004393985764278284) (lf 942187) (lf 942187))) (node (node (lf 5033287691) (lf 3309881) (lf 765688909446594572) (lf 5033287691)) (node (lf 6715398561535624495238) (lf 123159530725472) (lf 103359462277180) (lf 6715398561535624495238)) (node (lf 15772246155) (lf 981901278274338856) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 122606552907812) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3514795) (lf 81369229721620) (lf 12013707411)) (node (lf 3154468903) (lf 6862972500923845558288) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237843) (lf 9298023804341949300790) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315731) (lf 122606955855914) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280490633) (lf 927848735286345744) (lf 972867685371740196) (lf 119307280490633)) (node (lf 134153036398740) (lf 6420223625954293252120) (lf 134153036398740) (lf 134153036398740)) (node (lf 51133398212635) (lf 1080983771564343386) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 118753631862852) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 6936723444023752441864) (lf 4630814725)) (node (lf 2214830105) (lf 116561320263734) (lf 1098971775352242218) (lf 2214830105)) (node (lf 12953567392) (lf 8855274910680699322396) (lf 12953567392) (lf 12953567392)) (node (lf 1990819) (lf 1004423672578670604) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3260741) (lf 7453331359479384997900) (lf 86321394720907)) (node (lf 3825541157) (lf 1080983770423492698) (lf 8707854098070271393852) (lf 3825541157)) (node (lf 44535523139655) (lf 8855256906177794457646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 90166933315620) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243008891927830532) (lf 3482023) (lf 7969741127546529169444) (lf 1243008891927830532)) (node (lf 385041) (lf 7084387473004291375120) (lf 385041) (lf 385041)) (node (lf 48934106587207) (lf 9298276008120105762874) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028053) (lf 1062972119552196658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361555) (lf 878307490654584856) (lf 9003074047650059616292) (lf 10537361555)) (node (lf 35737953558569) (lf 9150368770466037219352) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 9150593986731289870426) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1004418178912763974) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 1062924286098735112) (lf 10134560903)) (node (lf 12953329809) (lf 1135014320964337722) (lf 1098976173398753330) (lf 12953329809)) (node (lf 47834057990151) (lf 1135023664799907868) (lf 47834057990151) (lf 47834057990151)) (node (lf 134156258156708) (lf 846758098034458644) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 9731956875) (lf 3457359) (lf 1062926485121990668) (lf 9731956875)) (node (lf 11342741640) (lf 6862873421732043227152) (lf 1098989367538090058) (lf 11342741640)) (node (lf 8781650092016033906830) (lf 8265069182209072152622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 122606687027238) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 3391869) (lf 7969795170742057713700) (lf 1237015)) (node (lf 7583834129) (lf 9150512881256066826256) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061472918) (lf 8265123235300205346880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 122610042732600) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 846767993974652966) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 8043645190834743672856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 1004392885984198664) (lf 15101304989) (lf 15101304989)) (node (lf 139105067180253) (lf 1062972121162809418) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 286727) (lf 2023615) (lf 1062972122102333528) (lf 286727)) (node (lf 8117414157133615939724) (lf 116561320149032) (lf 909820588183715882) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 8265123213309972791320) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 105012488110088) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 10268778629) (lf 3162419) (lf 9002749775282748817420) (lf 10268778629)) (node (lf 56628540203047) (lf 1008919577168183374) (lf 972892974139195448) (lf 56628540203047)) (node (lf 58829979639883) (lf 8855274917277769089064) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 860280998322323492) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 720655664502898824) (lf 3359067) (lf 81368424316948) (lf 720655664502898824)) (node (lf 7315218445) (lf 9297861653864642740240) (lf 7315218445) (lf 7315218445)) (node (lf 118211795902611) (lf 9298276001523035996206) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 860290894329774122) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846101) (lf 878294295977984016) (lf 8707709969688055742500) (lf 48932092846101)) (node (lf 16443220147) (lf 9298275985030361579536) (lf 16443220147) (lf 16443220147)) (node (lf 14564368537) (lf 9150566958536455831630) (lf 14564368537) (lf 14564368537)) (node (lf 70926621024313) (lf 1062972120223285308) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1597587) (lf 3252619) (lf 6272523563778688778248) (lf 1597587)) (node (lf 1826977) (lf 981891932828155950) (lf 1098971775351947306) (lf 1826977)) (node (lf 516151) (lf 7084333436405832597532) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 860290892316508172) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3506491) (lf 7969795157547918180364) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 136353670520952) (lf 103361072889916) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8265105207707556298792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 909817291058266148) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3260771) (lf 972858889278717972) (lf 12013756563)) (node (lf 61026049777679) (lf 8043564121643404345360) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785941) (lf 9150666024534118629430) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 122607492333618) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711134356) (lf 1008913528579162128) (lf 1098968476817162276) (lf 972865490711134356)) (node (lf 31339772698647) (lf 7895963151853741735960) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1117015867118256224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 12818645060) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 8707628889501600137224) (lf 10000375941)) (node (lf 2214797329) (lf 1080963977066709046) (lf 97863514652722) (lf 2214797329)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1062972117002059788) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3211591) (lf 909804095509397516) (lf 9731940485)) (node (lf 57728185999397) (lf 1080987068958376032) (lf 108857020432452) (lf 57728185999397)) (node (lf 44535523106831) (lf 7600896323561772761134) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1062954526426628132) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312403) (lf 3277173) (lf 6936741473815424745508) (lf 10537312403)) (node (lf 4362461201) (lf 9150422809263519252496) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151126) (lf 8855365002464456196160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 105015977410616) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 981874339165716504) (lf 765703203097755686) (lf 12550627475)) (node (lf 66524279136297) (lf 8043600154838469885976) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567305453124927516) (lf 9298240000213807661152) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558125) (lf 122608834904134) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 6936642381429482881036) (lf 13355835527)) (node (lf 303139) (lf 963875879145463872) (lf 990895278289027128) (lf 303139)) (node (lf 12027736550504384708614) (lf 8855446047466539712540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 81370236354580) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3244369) (lf 6936714443421567451156) (lf 11745222795)) (node (lf 129205167055019) (lf 7895891089861657165840) (lf 1098997064119550032) (lf 129205167055019)) (node (lf 62128917192721) (lf 981901278676992046) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 122606687125542) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838921751) (lf 3359103) (lf 891802890870915108) (lf 5838921751)) (node (lf 11289920815357227327522) (lf 1008922874427998224) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332287348761) (lf 8855446067257749012544) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 129757338239032) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 878307490923020316) (lf 8707709970787567370278) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 9298023787849274884120) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053717661) (lf 860285394489851912) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 122610042732624) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 8658067577) (lf 1062972122370768988) (lf 1106053)) (node (lf 270359) (lf 1080956280485314600) (lf 93465468141610) (lf 270359)) (node (lf 139101174472891) (lf 8855446045267516456984) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095064) (lf 1098983321566609416) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11342585993) (lf 3326259) (lf 747674510937079820) (lf 11342585993)) (node (lf 88859811120682653817520134) (lf 1080977173353726030) (lf 1098997064119550008) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 8043645199630836695080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 105014366765092) (lf 7315742795) (lf 7315742795))) (node (node (lf 87970662154376) (lf 3539291) (lf 1062930883168108564) (lf 87970662154376)) (node (lf 499725) (lf 7084306408210998558736) (lf 499725) (lf 499725)) (node (lf 133605361377491) (lf 9150422830154240180278) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 122606955561002) (lf 8255332403) (lf 8255332403))) (node (node (lf 84628054144109948558278664) (lf 837748699420712976) (lf 90166933356580) (lf 84628054144109948558278664)) (node (lf 12684927125) (lf 7600761203478323494936) (lf 12684927125) (lf 12684927125)) (node (lf 136904298930329) (lf 9150666037728258162766) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445950812216) (lf 108858027065412) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 1826971) (lf 1080971124630487086) (lf 972870983906623530) (lf 1826971)) (node (lf 1564855) (lf 8043564128240474112028) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122604942295052) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3408193) (lf 891789696731381772) (lf 11476787339)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 8707773033276978577468) (lf 22542605918217)) (node (lf 15906611341) (lf 8855446054063609479208) (lf 15906611341) (lf 15906611341)) (node (lf 8389533805) (lf 945860936114782244) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 3211625) (lf 972858890352525332) (lf 1220629)) (node (lf 131403384971407) (lf 9297942718657935556624) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 8855301948771138011194) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407238955417700) (lf 1004411580500721714) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1269787) (lf 1116999919636250640) (lf 8117540260117842952228) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 9150341748868272947224) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 129749620613188) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1543577607) (lf 3375385) (lf 846751501300236296) (lf 1543577607)) (node (lf 6510092321) (lf 864793393975787578) (lf 972875381953036338) (lf 6510092321)) (node (lf 1728707) (lf 9150449837458353291292) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 860277698713649172) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3342663) (lf 1098955282677530636) (lf 1171471)) (node (lf 7046766601) (lf 1117024657037197347) (lf 129749620490308) (lf 7046766601)) (node (lf 61028197523471) (lf 7600923345159537033262) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 1098968476817285156) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537345173) (lf 3424633) (lf 765702101975515172) (lf 10537345173)) (node (lf 335889) (lf 7896071233846752313360) (lf 335889) (lf 335889)) (node (lf 135804250415303) (lf 1008922877649223744) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 14965833784) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373275) (lf 1080953530968047640) (lf 801732000116785190) (lf 14698373275)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 122608834625599) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329235005) (lf 122609103142986) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1122313) (lf 3260709) (lf 6125057699778824273932) (lf 1122313)) (node (lf 1351843) (lf 1008911880586788928) (lf 118753161936952) (lf 1351843)) (node (lf 14430036103) (lf 6862972514117985091624) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 122605479264276) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3195219) (lf 8707601874500905631764) (lf 1187857)) (node (lf 1053937981793255562) (lf 9297843639466133225488) (lf 1099008059235991632) (lf 1053937981793255562)) (node (lf 12396716473473078771728) (lf 1135023666007867438) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194665) (lf 122606687223846) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429659287) (lf 3473791) (lf 972867685371543588) (lf 14429659287)) (node (lf 12282388627) (lf 8265105194513416765456) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977304) (lf 9298239982621621616704) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9150697582724241866934) (lf 122608163520572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 1062940778772856870) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 9150512885654113337368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 860290892048072712) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 972892981051457618) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 129757338239080) (lf 1597573)) (node (lf 778267) (lf 1135014319756378152) (lf 7969840210036866383914) (lf 778267)) (node (lf 12953559197) (lf 9298239960631389061144) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877))) (node (node (lf 1812045835) (lf 3522871) (lf 765688907030675468) (lf 1812045835)) (node (lf 100616656707719) (lf 119860995244067) (lf 134148204068920) (lf 100616656707719)) (node (lf 15772278987) (lf 9298023796645367906344) (lf 15772278987) (lf 15772278987)) (node (lf 8255266891) (lf 846766896274964516) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570207763) (lf 3408225) (lf 7969840197942238478356) (lf 5570207763)) (node (lf 7315365925) (lf 8855193839290336739344) (lf 7315365925) (lf 7315365925)) (node (lf 8043744303020015894674) (lf 8043645207327418089526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 972882534281707562) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107194376) (lf 864780748316999696) (lf 7969903257133114802212) (lf 84628054252200188107194376)) (node (lf 103366039732372) (lf 8264843990133075312664) (lf 103366039732372) (lf 103366039732372)) (node (lf 51133398278219) (lf 1080981572541087830) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712122612) (lf 12818448452) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 738665111048454152) (lf 2483134469)) (node (lf 1564815) (lf 1135014320159031342) (lf 8707836073776157229098) (lf 1564815)) (node (lf 4362543137) (lf 9297942725255005323292) (lf 4362543137) (lf 4362543137)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 1062926485121597452) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 1135024766928781398) (lf 8117513251714218213436) (lf 7046766631)) (node (lf 129757137682572) (lf 6863008546213539004462) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484331) (lf 972867685841567780) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182728842672787832836) (lf 3244397) (lf 6272640672762163413028) (lf 10182728842672787832836)) (node (lf 1071961176664227982) (lf 8264961079325340647440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098997070630109332) (lf 981901279482298426) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664576213) (lf 1004421476105519154) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107144219) (lf 878294296514854936) (lf 990882084955062308) (lf 6107144219)) (node (lf 1107989974220161190) (lf 7600842268271616311320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 9150593984532266614870) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 134155384815684) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 1062924286098440200) (lf 4764852231)) (node (lf 15100813469) (lf 981891933633462330) (lf 1062947375842721842) (lf 15100813469)) (node (lf 1459221259480481796) (lf 981901277469032476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6778560549) (lf 860280997248581652) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 3260747) (lf 1098955282677628940) (lf 3154239499)) (node (lf 11342758052) (lf 5756068777307456864272) (lf 1098997064119550020) (lf 11342758052)) (node (lf 1071978770998051014) (lf 8265006131814288850990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312389) (lf 3187075) (lf 8707628904894762926116) (lf 10537312389)) (node (lf 925713) (lf 9150449830861283524624) (lf 925713) (lf 925713)) (node (lf 135804116066455) (lf 8265105220901695832128) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 122609640030264) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069845) (lf 878294296783290396) (lf 972868784883171366) (lf 51129237069845)) (node (lf 33539064487979) (lf 9150422813661565763608) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 1004379691844468744) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658288700) (lf 990902975072010314) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 6936714439023520940044) (lf 92918464454791)) (node (lf 1351717) (lf 1116998271643877440) (lf 972886377069330488) (lf 1351717)) (node (lf 14564253833) (lf 8264925063722461151272) (lf 14564253833) (lf 14564253833)) (node (lf 15503777959) (lf 1004423673115541524) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3359063) (lf 6936741465019331723284) (lf 44531361882121)) (node (lf 499755) (lf 6862891436130552741904) (lf 1098997064119681112) (lf 499755)) (node (lf 50033618214931) (lf 8265123225404600696878) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184976) (lf 105014501376038) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642887) (lf 14228676643) (lf 1098968476816965668) (lf 14429642887)) (node (lf 16308920467) (lf 8855419019271705673744) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764505) (lf 1008922878588747854) (lf 119311441764505) (lf 119311441764505)) (node (lf 66528440393785) (lf 945860937725395004) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121508719763613) (lf 1116999920441557020) (lf 8707836071577133973542) (lf 121508719763613)) (node (lf 4362575931) (lf 1080980469002928152) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 122604673859592) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1062972121699680338) (lf 1007735) (lf 1007735)))))))
set_option maxRecDepth 524288 in
private def p38119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20521b8c27506e14f0e12c81aaa7830d4c67153bf880a102c69c53bd88ae04a429053bb8f7a0fda9dcc4570a414ede336805b0d1e01ec9dac93b108b246c42243f9886a0fe29d9c6b1017a0be219fc439067d4c76219931ca7634ec484e830321994ec618c82ff21514c5618b9314a0e31944347506d8dce1b8c3244193a0e2064c0c6906ca0e342ec0c59070a75f194422f53ad84ee0f0415753ab900a1e8a9d4d04b057e419a9d3c8190fbd4e960bb856488bb010422e48c992362322429c91b10a54e8e22581e710764e8646c939f919621564598854a73b18bc31887c8a52319fc948539b84d611129ccc0eb02254e5e2118444a72b2074220539384ce11129c8c44b08bb195c22e538f822e213294bc7b91029223e22986050c0611f230ec269252d045e4af888e8223045c1158110836b17fc135861c836306c411481b4a71b04cc29243b3885e0eca9c5c83511854e2601d845c80df114c03780f508f90e160189325070a0f029c2c05105114dee301817f26f300c40e38242910f25c4443536f8bee18440f69351923e218e4b48862a68b15cc9a847b98f721edc324532184ce4a5e0758114851309dc14442ab84f20aaa948c27926414a3e2198446a503114c133811500de03b423e527f837e16c2926c60501ea4d12271c453067e138c03a847ca2271efc28885bc9ecb22ec492c92712493d860279335006124fe2c6879c842703ac133810c84230844113821291b304740a248518ca60a02420c67500c611ba41ec875106b258442048318dbe1c1201fc03f252520be1378873050120ae03a84868b3b09bc1688280807f00fc245416991fe25c442b403f807e05a485d80b324264de433182fd22ed05a69b7929702d21c44926859d252a199c1c5832324d905a60b492950b3b192c93b8459119220d443c866322ee09bc9bd927e82d300fc0b49281017a02d4909830f21751166225845882d31a5c41e917724ee4dbc94b864b250a1bd441786b90faa49b42ce882b02d212022ced27708964dbc94b88c110764e120b4d36f252e192c34b86f5007e20f48bb9277105e1ae43ea926d0fa64a44225809d004e008431986310c5a3d847b28829111e236447a8499092e1674262847d127e148c29784592226231c022883110a20e2c9268275023a0dcc18d81c502d124fe2a2927708964a3c2828121023e49341c89112905f112c325893f105e231422c483d907a00fe01f9276a70f1f4c39b5375824e00c201fc03f22ee011c137864b08c2232441a887924ff0b2c140403f807e49dc9b7864b24fe42ec020937508c3112c23053758cc64a5431a8633009a00c408c92970c5e2304415888f26ea0e2c92682750e220dcc1ee82f9061e484a93fd27f26e94e0612c81aea6eb4dd4936527f9ece3d8c026803f0c6a18cc018927f2226046493b844b0cc64a549b792970c5e20ec460882b111e0e2c92682750e220dcc18183dd05f2484a93fd37704024cd408480d4807f49fc9c0926d007e49dc0229385872e444a01fd27f270249b431a862f1ec63d9c8bb803f21764e1c909938505f14e1e93f937926f7198c9bd5381a4fe4dd49bdd177008e49da9bac66306324a520fac0d503ea07e4121527f8c6a18bc7b18f6724fe4dd48bb8663252a4dec909938121760be49c2831924d94e160338065002e4ddc9c1c3ed04854e0693f937522ee198c18d9294a6ff23149bec953127d4dee93f937522ee198c9bcc30325294dde0fd810b01a94dd603491df04e2192c15c8280a4ff01ac93f927710f220d4464844d0c96117a9b9c7d50e6d4dc637b868ca6df19948bb8661062a4a529b6c831129e1cda9b5c77503020f0242cc8d912be230241ec3090642484c05990ba9077196c022846082d305140a18015048e05a40f8886110c620f441d886910b2089402a819ca6d3047c0a253678eea06042b25365849a0894307886912e224729b1c87726c32504428535f8b620894488896910d54d760b6875d033a1e649adc85d124e256a9acc6dd0e094d5e1158229067e202c1e153558d52192401582f8a6a71b7c19f5351885e05ac3af83b50f3222644b88954a69f1eec2de534da69a0c541899034a69b40b418d9042a69702cc06a53498bfe18729a3c7350c4a1a3a99ec007000a4cf2917d20b0f1248ba99ac1250246090a43ed33510f94d1637484e2a68710e4374833ea68310e419e533f8c0a1ba4273515b861a456a99ec71106e1221630284e2907320e444248d59236235299dc95f11b1233641588cca673001c000866f05294cc6003800526614cde466933592be24d2454c839115123ee41888fa8013002400093338cda11b249bc68f105b20b449b533187be1c441b948939062224a467c82d119d4cbe46e895311f121fe4b0887e867310e419c48e1906a2382996c95f10f94cae40d88250d714ca6337868ea64f248c425c947109505fe0bd817f00614c960be817900614c8e0b98171006111162198444a64301d4156531f882a4c7612e8444811322ac4b8896480ff01fc0448030a6370c5418982fd21514c668dd831b21114c5e8e3831b211d4c5618d830124494c4e5b98b6f0ada2daa988c6fd0df64a72987c22b0466083a985d30b146e0d3c4d9530d8df61bf496452658df61bf4932530b86a20d9c4c9530986a20d9c59a445b8896116a983c2570881) (ReplayFast.packedGroup 6 0x51960eb87c70b7d217e42f8916a8c703ac9a054618d8e1d443fa545fa6a207c2a2ec6c526b1516e0df81f0a8b303aca2554579eca1842a2ac02105f1514e0de81f0a8a321940f8544f84d2186aa26c85d1175512e36f9340a8931ba49a0544791f6231aa22c7ad0b5d510e3f09441929e247a223c433088d50fe2c49348a87b179c30d543b919221baa1cc92f123950de41b891ca86b0974947543380ca019c121543184c64a3aa17c2251265508e36e84e4a813008404d53fb8cb6504a9f1c0cb00614f2e2388566a75f1eb44af53a38dba1c1a9cac5cb0c1d4e260b69344a6ef0114a09536f8dbe0cea9b2c3e926bb22c44945357929e1f8a9aac4392845138e21c84e283eb013c0fa4385886e0e129a2c5f726c90cf613c833ca66709e49e55307849a4dba93fc57126b9322e13c9408943b09ec9aa497b8caa4e1a4bcc3d1268925de1aa93fa92eb00ec9d74973a7c628724b8c3cf191525a6215939492cf112c9c44961808a4e8a4afc5f924fd2566116935692a71134999485184de21424a3c04926ed249e02288d892371d9c49f436d84ea0db224dc44f093518462fb861088d71134235446f889a11ba1dac42f07690a5e1388296852709c4149429584e20a5224bc44f092d0ede21783b6866310c4198428184de0a021b9c27506e50dbe13a836e922b10ac98344418856110245fc04508b51416228850488db1134236450188a21402284c4510a11140e22885028b6317e42d844d98bfa1362436c8bf10d922f645f88bc916322fc458489f917e227a42fc8bf10bd0896493822490cb249c43248e9924e23a2459c92712292176493885c802b22cc00a488d9166223243dc8b310f521264598848908f22cc42348979166225a419c91b1065243648d890c91e7246c47948fd923623f24a2c9471289239e4a388e692032564480494f92d2259a488c969122122b64b488ac925f25c4497483792e220da487c971121d23fe4b888fe91c725c447148ab92e222aa44cc971113125064a0894e9233250448c490b9282242a452c94111491ed64a987b491df254c47748dd92a62372483c961120d23b64b088ec91472584451492b92be24aa414c95f105123d64af88f4900725dc401496f92f6200a4b1c973100524ce4bc8802926325d4401492f92de200a3dac9630f6918ae497862a925b24b4315492b925618aa438c9330c5521be498862a844b21bc112486d90e20892434c86d044920de4348224802b20dc00a483390660052414c82900290f9e21683e687d310b41f445af8bf216ba2a7c5fb0a9d15462fd855089bb17f426e44db8bfa136a24ac44f0929126622784988927113c249450788a2141a307c5f70c1d18362fb860ca7fb095c9fe53f785b64fda9f5c43527d54d3e300934e9a4b0b6c692444784d6111a9e3c279278d4e9630193a4a7af09ec9eb53bb886a4eea9e7c457279d4e661339398a71b1cac9c6483b889620ea420c44d1081444e3009112a6a710e49a9433b88720cea1a0c4390681139e30284e685e709ec17942f784f60bda17ac27b05e916e630085b8895f115425744e18c0a138226fc60509bd139630284e4877f10dc1df43c3886e0f0a1e2c4370789147622b851c87f710d41fd43f5886a0fd21f9c43507e50ab613c82ac855309e415442af84f20aba17cc27b05f1149622b85248a3f115c28f42a784f20a9a2b4c6030ad1159e30185668acb180c2b243bd886e0ef21e0c43707814c7e21a931e871309f41c442fb84f60bea23ec45308f9148e22b85228ac3180c2b045638c06158a221c4330885170630085c08b7b18042de45bb8c0216ea2dfc6010b7d18662ff86188c2f17fc30b461b8bfe186aa03c453280d50b63319384a78b115c9e253b384f64eca9cbc25d272d4d9e3019366a6d710dc9b5542b8dbe1c1aa14c0490135509e0cc94259242216e4ac885a867b0a9c1568679067921ae4358224a84704a499a93a500dd50860228460a83f0514a0ed39f08c1506e08f845e9207249c481489b92b2226a036c06d04855066a088734a82f03aca0ac2610229504e39a8461282323244a8540f823a117aa06c2630889502e4298950a81301b4a0282aa8d771aec3608648905701a4415540780ea19fc23e540581e603bc0185403803e18cc14454018c76009415553ff886e1dac0ba83c0a7fb17dc413860ea7f70d5c1ac8b5c8a43115c29053f9887203ac9a953f784ee01349e393f58c5a0a229f9c24b08024fc60de81eea7df093449481ef10cf22fc43353ed86b60d7458f53eb8f7a0fd2309c5f70c254fa687d91e903ca42529f3c6db0db219229f2c43702ea0ef25d4c92112af25644ab43cf879e4f945d583cb17514f961eb83d1190d0f3e1ec83cf07aa2f329f1d3e3137e0f5c50553e387b20f544e353e180d2012c04d53df86e24f7608b88c0a7a320143fa445f889601140a1939f08bd148639585209917322c9e853db88ae14fa624d3bf18ae0ffc6244521826614829eccbed07fe2f7a50eca1d15020f4c4ed53d788aa1ac432443f7886a0fda9eac227046206aa692c04d00d2026a645cd2507a60f246454d25993a0f3469253d3845e08f40d553d197aa2edc1e38beca7874f0c12c823104194f3e0948522a79b007c012809aa79719f49e353c98c0617fc2cd53c780d20ab29e2c6010c06147233ec67d0cf2)) (q (ReplayFast.packedGroup 6 0x5632712c435086e37a6099872b0711345e17e8eda97bf35d41e88d22978f3894acb8edb1dca10d421b880f08663bfc5e38e5b073a0e441cb8f070f3e3b7c774878918920f7c68b81571a720f249ec4bc79dca3bd45e38399087a3ba25e3cef5026e3bfc71295971db63b9411d8435045a203c21c8f070f3e193c3c48eed267a37a40d5818b178e0bac5ef533d9dca10e421e8ee907163b7c388959f0e6a252c08b933d1e070f241a2835b166a024c5e34eed9e0e3894acb8edb1dca50b47768f03008a567c76f838b061a3ba277aceff1c4a565c76d8ee51026203c21982ff1dd20e6477a87071e0e1e7c37e87891ae956965af834719c5568e21a843908662f641758bbcab2f10d421c95969c4b3b9421a880f087210cc71295a307323c1cad28eff0f3e1e2469c8ce305d63b6cad0831b1e05569677f8e252b460e5c72d803d07323c1c1c58edf1dca193cacf55a39c4a3ba4191830b1e063b6cad0c435087252c2acfc711023a502c1b88895022e214c4a5814307ae1cd2a05c3cb0792050ca058734ab3b011cacdd4d110a156664648460ab2f02cc179559583ce05129b1c14326c62142ac9c04302864d8c14055918cda41c29dec5532779563e38c81210a09563678183211c49562e3888734a79f1c7c9e7558982ba06baac3c437087201a415355618ae25582ac2c42d0f5e24baac1c89911694406023804322011ca613d827906751c963948724ab031ebc3f0557f86fe04d438f83a48ea31cfc3a8906caafb1ad425e40b9817202bc25e550784aa0374a838612aaf7034412d820eaaf300e4166865d00f655de41e8280aaeb016401d807b2716116aab9c58f091555c63ae816d04a6066442b88ff0aa2118c242556f83ae1f1c2de47478e8e1e82a81c81b2a0555b607380e9006155ae0de87af07cd55a640d85c50c21212e134934883b7092448e8923106e212c0ed8106876b1d8c0b783b4aacf4c7ca52556588220baca5a55638b9607c2ab0c16d0eba153a401c6ff128a200aaafc5cb29171024a45555d85aa0b1c8e1555baab60b5c164917aaab7414c165903aa6bb4d74307489f913e24a2aacc267251d555e0679555a64a00c41bb83c0aaa70dec1fb4f61816609ec7b05551849a06fc2e3945fa8be183aa41c24d290554de1e89536a6cb1ebc0de9364aa9f0f440b5875f0769553618d83152115552e18d831520f9552685f831322f9551e8e1831321cd4c16aa3929d0f164c12aa3c7870f264a82aa2c5711b3953b63d694eca6334c6418a831321c5550e16382d52371550635b87e2aa7f06042b44ba58b8a2e92a9ec7ad288554ee129819caa731d743cb553782d65092a9ac1c7041104c6098812d048554ce6478cbd296a30a2a98c163041154bea468175071a06baa12c82104a615cca12552d88424e4a2f1c25f0b12178c30c552b83960fe25c0cd8f09d62e02a94cc210b8a304aa93c8250d6e1eb42e287e0a61f08cc2f8841d261e4eeaa92d5251b9a2e2c2758d96aa4b549427784ed1b2554965c384e916cd4dd637480f509c94c3e115930f041a034c9ba54fb82de53eaa91c0b32a3d548604b8114aa3f1aa417b551d85ee02dc0598112aa37072c9dd54f1834e0b8aa41c1bd0f66171c1f494f103e151be2f587bb093a51bca3085b9097208cc28886bf290613820adc0f305460cfa0a6c14d02b600c2a8cc04901a9545e2858564a86f17dc2b7816d286e184aa8ac059052d05863748160aa270ce411c83c4aa231abc17c550f8f5a1f82a86d4f103dd542e19c82ed264954261c09404aa0f1364473c8e7124554160e381510415540e30794410fbd540614d94a4a887206ca2154ffa80a0cfaa7ec45708aa16ea9f1c58f035d058607a833e82b317b4118817302e205640b093e2a9f71d8c1d954f9a49a4ecca2454f7894a07542df54f583a2090aa79c23311095226a4481f0a9e32194457548b837a1ebca4581f0a9df1944230404f809e0352a76c1bf0b5d53ae11985bea9d30a6419d83391016539e11c83c2a89303d4a2454e5905a230aa71c077298d5386859831322d5537e025943300615376a19809aa9b7510430754d984660452a37c7bb28dd535e2388480a9ab4ecc25c54d3896e186aa68d49708c1533e03b8484a99b23fc48e8612a9970a8c1c08030819b031c066937a922306f448854c9838e072401854c785160b92a59c1cf0485244620494b291cb244447254c58eda2052392c7251029530e34794c1905a21d2a5fc8bb297b249430954bb837a10040f854b98b96206c30854b7900e0fe2a5ac1bd29671ebc1f454b18d520bd2a57c313214552b64a788b682ab05540a48030a9570a641e1823926a552a60689486a84b184ca12819c82c3034c0b0820aa94f1794a2754a586720cfc37182f8a94701dc08a54a18d8a1c22a4fc5e528d9527632f949b808e526622c8281292f21ec4655495847206aaa26c441289a0672a49c7c70b81524604b9320a91f05bc2a8548d82ea0f021c3c7c1039e0e1c1fd548b8fc25226433896ca90f025c088548581da0452a41c4730c91520603482aaa8ff0bdc1fd547d8d961c12a21d4430c2151ee12f85e90c3551e62f2861aa8ef08cc0875475837e1724a39c7ad0b6151c623f8114a8df12742df546d84d6186a0acc25902b2082aa35c49d249951a60688112a87b097ca1e5467893a) (q (ReplayFast.packedGroup 6 0xcc21a843908660c9c21e8ccd19b230bc204875519c90f9e72b804503b2507a17dc2a71772388417d95971d1d0bee1538bb91d460ad471082fb2b96395c0228435086e0e2408c8e251d6e1c3c72687351c5220ec76788cb1d0221540a28143048e0f9c74b42fb9c4a3adc387863f05f63a3c70e8ecf1a2e38a625b84b51d863ab405686a10b3e141c99784989a2f18fc17d8e8f1c4a3adc38780051d26395c1c68e971d3a118446389411a2e1cd270ec63f05f63a3c70e8e57071a0c3474e4e1d9c4a3adc3878fcd12a21cdc3e5843508661f543e98e9d1d163b0a5dcce2907162ee41c882b51c4a38747198f752b2e3aca70ece2f1c3a39a4acb82ff1cbd38be71e8f0b1ca238ba785d59706060c647874e519d0239367e689509c7b38f47bf959705fe3c6a714c38b072639447c895971e552ee61c982a71ed640a45dc8e4d07163e34acb82ff1e512ee615a8bb9071638bcad082ff1c513c0e3cf878918912ee6ad0872f1c4a10d4407843307220e2c5dc8e5f1e363c2c78780451bee4da43cf8f250f124efa6fbd361118e20ea5dccbb905fe3d3a5dcd42d05fe39a47bf80450e1e047c7348033047608b421b8439064e3c0c0d58df70316568ca058bb89e071cbc21b880f087210cc3cf8f890f12338c7818cc8a6e3062c22f42b5854e0ad432d86551d4640a67da838b2b423dd4759c2ff1e250ad615382b50cae3acc7b5ced520520e2cad08f911e570bfc7954eb38ca20e4c76442b59d460e4c7dd42a784fe574475982a7008e00cc15a8f6a9e871184465887b008e0a0415980328e1b04647a143e78e5e38941b58435086e10cc1e883d71a22346c0de85410b8607c443088ab07ce55ac38687369f9b232441d4eb3854e3eba740c70f26e5345e0198439086610f41938d1702ba336217dc43508720bea15ac2b5293139b63c48734854f39b4153485f90be0672736c04700660ae4acd42a79c6600cc15c82a710a2010c7369597071a5732153c875105a0a9a5e3c43d19350a9e019866f05723aca019d37100660a9c0238fcc854f2f1c7408033054e194cacc885110f223242308f12ab330bf40195371854e0b2c019536d905a4dc2998c66d1f3f1bd43464f958cda383a759cf9f1c1f1bf43464de585a22142154c18f02850a9e5e3803305fa3a04792403385520a9c7598de51f2a00ec32b8e0f00662f1a7cac2a91d6608fc11695d69bcb3acc1538de51d453ace5e395d51d462f1caea958705523b2437b864d086e10e403482af0cd20ac4754c68d1bf724ec1e3c8c908b10aa61538bc71e0e0aa47648ea91d9e19b41e38ea3096a37943288ead1d66561c26382b100121bf446689350d190f1e15382a91c42010475142a9978e575499842a7978e3c1c9b682a70562566475195d51bf63e547d783c71f6a3d5449d95a1108a0aa2accd36d178e08fc11695992baa575e08a8faf10261ad438186f72bae10e421995d9868e0d6c67055d7887210ccae9cb5d068a2ccaae2c66d0d1956669b68ea2a7eb1c1c08986fd02022d92153d36d1d460a9c5e3536d978e4db4aea95d11d921184461882d2baa57129b6cbc726633c1c2424fcd9f9a2f1a811c71f2771406e08f8142a00321ec1404de5808e00ec6f24fcd85fa3a047894f43823e10d421b8e2507121c848004e93823a047c7498e251d6d385e9c584609c0300ec230938b00f137ce46a886e9bdb4db44694de185b200ec46588c3108e20b403d83d120e10f1e7838f950cda3d5415883c70d1e1a343c486f72ba50aa6407805b2b7a01e40c582a90f3e0e7472f839905fe39a2154c185087210cc1ad83471a2e338a153c43708720a9c00b82a880673a04aea8ded00660e646f04033abaa10dc21c8e171be600cc00b8283054d00ce0198e0105520ac46f7d0712b3224ea6f0c2ff1bed00ce74095d51bda380401980451bc20aa41589071126a045c1c883971bde4cc46fb42a9886e10e49fa82a89ddb005c1444e81886a10dc21c8bcb85ea3bb417943c7abae3ebc32b901b078e568479243c7abae3ebc32d90231e0e3f34aea8e0f007618847b58e0f047610d4116843708660e4c1cc839d1e863e2474081ab07be062c08e8bd917960dcc1e38895108a56f2aebc64d0ca2193cae9cfb51f76568478983992ba5575616d9586aba70bfc7ba55d1aba2194c3288ea2aba33ebc32f8ec8ab9f07a40a255cd9e260c147ba55cb886a10dc0938388ab9305b4a9c95c7a6b60662ae2cf071d5219b4ac382b10d1a1bf475955c38cc21fb43ac55c192821cd2adfc5b30a3956e602395b9050156f602d807a9be7385c3c48df2ab771c7c0948531277156e643a95b7905a5642adac05b031601ea17dc0b305f538067838437087219a433682af00d23802ad9c8791192259aad8c6b1017a0beaad7c903126556b601c8850ab571a6449555a98d42125aa5ed4bd1139569e2b98db6a987194ca618850ab1b15bc6e353d98cba0a025bbc5710ae62dda5bdcb7b15ea15bc5c353638bfa0394112533d95ca0f2c5744f71823a4d8a783c43708723bfe33f8075055d3bd677a8eff20221e248034eff8f261e2c8114ef59ec63dac3c38f709ddb18dc01082ae9dd308043fc4ee58cda11aa76fc0ad0d42126276dc7f31d17081c2134e5b8f0e1cd268bc437087210cc66083d117792f1e5e38e8b1a2e2f1c74595972b42) (ReplayFast.packedGroup 6 0x301480f8f8d98360c3c7934c1b8c02181460ac0bd0d6212ba607c7f10be5301630086050d4e12bc05e8f2706170c2c1838f8b072e3b32401c11f007a200c80f84b11f66405409fc1e7027e2f3e9b089d3918e116a401c803007a047c228813f26c2231c22e8fb2900704dc071823d0bfe08bc30081d903ce079480a8f8b1006409c3f885f30a6606ba401c1e7202a076427d8803179e3eca401c72f026e038c2ff86010f9617cc2c7853e81c7200c4e9900901c614d429385331d06566c7d94bd19d2620ea087c54d0a96134c268942e81c7274c8048241045e2f4472580e31fca30147e7847f1fe6043c70980ff15d9038e40188110962038a602cc05181b131c7f94c058c0a2fc25e8c803102212dc07149d3901a15ac4e987a317a1274e2b58b6b101a3ecc602902713a61e7432d8c0d0ada276c22c88c712821cd4301860109fa1c447fd938d1e8930366029027101a15ac3ce85ff1832302e3c58f6c980b3ecca9f880297b74d8446388be81c73fcc38085ff0c0a2ff45f884e917fd038607080e310512f5e4ab879897a32dac2ff86030b364024600856d17f9274e2ff8601181e2dac40690090f3a274a5e7c6030c02011432d883b1196231c42a894102861cdc08c811f0e1614947fd4b978bfe18045ed4b938c0618047c849d38ada304a4e7c2b72ae9200e80a8809101a18047b68bd70f3e30143fa87f9084a10844e988031826171c5d14803a02a3db44068bd70f3e301440487f50ff2109421089d30836409c6ee823d0c0220843c5877f20124f2440189d1139e2f9c1e583d5179e302c5d848038d6a17d430285c7172e2e4c3d986c510062e824e9c809047a17fc40689d513a630645f483cb07aa2ff45e88bb31817518435f83c107860de4603c2a10c91200e36684e91005301680a85ff0c022e744068bd70f3e409c7b6823d0c0630146038c1b13aa30643eb8bfd1f16058c20f854117d24e341e583c117a1301e2ff8601173a08bc11b85c51806058c105820d01a2107c57b835b17dd301680a85ff0c022e744068bd70f3e409c7b6823d0c06274460a8c130fae2fec7c58163083e15045f3938d07960f045e74bd7a02a17fc3008bd7180a2e765ce8c07181e172c60a4c078b8e172460d4c058bfe18043aa8bdb97f62ff42e38b9897af3db480a8809047a08bc11b880d0c0230147c58445041e08340b183951efe0f041fb8ffb17ae1fec25a8fe50b3e2fea5ebc60117ae2f9c5ed84031829301611e880d0c0210941c7841f07822f5c5e78be70796304c3a78bfa97af17fc3008bd717d22f441e58bfd0e9e30625ebc5c517de2f5c60183cb0e9e54a25cdc5471f9d2dae2ff86030c022dac7c68c05180e302c80a85c70b8a2e6c6068755101210943fc4c0b96d63ecc60585350a4e14cc741959b9ff6409c08f95998cb6117a605cb6b1f66180c7c68f6d101a40243d18c0b0f16409ca9fc5390a5a3a0c7fd80452a63047c9f1c8bf1d273a4c4654f8d96d6057411e822f27c53dae1ce8ecc98bb055c2f94b6b8c062fe47b590150c0618046cd85ff1b3a171c62e8241045e3fcc5b580d11f193dae30185ff1b3a18146bd95311ed6367aa98c6030bfe36744088241045e3fcc3808b6b096e3e32a3bc6c50e054efe9cf813ea653241c4614b6b8c0618146bd84eb16d53e3604a810e9b7317fc30186010c0a36dc6dc84e91b093e2640887069ed713a47f94e479c96391c72293291f1a4efc7c48e4b0ca237ec7b54f899c960e747c453bf9f1a391c7228e4b0ca239543c394772826011c9df8e22a8ef180c300870b0e1e38fca05c1290a494efe32883911c5a38ac16a87111ed61cd49c7c94112713e367258e471f194dce37686c89f1b387c022865108c2230c41693731f1a3daa9b9ce4526531e4c7164f7f8c0618049944e479c963dfc7188809045e08dc4068e47008e00ec0228e231bbe387c0d3839d072238b42228e550f3e0fdc3c493c92a623122723ce4b1f1a3dfc71886511c5a118446588c310aa21ec41682811ed6388c3bc87891caa0e741c98e1f1c56047422f8145030a07a49e485331c8d4cbe38f93c4a65304a428f5029919607a47e6c85502893e4622b938c9eff3dfc7c6c2d51c593e261658e229eff3dfc32884611196230c43d882d1ed638b43c48e5507320a047114e399c72501c7134f7f808e011471183971c3d3dae32886030c0a564471c94072652389a3f1c81b0fc53d3e2e28c5e9e871c5c3d78372974b09e413b82de973f106c9dd4b9d973a2e945cf4f2ba9ca1a32794c6511e4b1e4c161868e96f7089ca3b4b7796ee2dea72dc64f1cb53c6e1ee82f89e1f018c14a4f0b9c9a23f444a4edb8f0e15d276ac1e526d13b3e3dd85b89d871e1c3444eb7830a166a756c0a30d2e125a74bc66f2a293a4e42a81429d1f1dd4a9f4e8b88fa01ac2454e818cbe011c7a14d179a2e1e5a734c43508663b6a72fc11706d9395e32e8711050239461b8811710e51c363868f129a270eac1938292998710d421b84391a260bac6614e4d82421c642834e3da6c624ca717d5971e2538a60c6807a9c43197c70ec04708c1345e45e895c97730dcc44b88708e1b0c9c019405d84e2029402e801487cf18fc3ac42fb8b3e141a15ac11d008a050c9c78370854f0a9c15a8bb91d46388417d8ed5072a0e3c72b8e971d3a1c34acb8e8f07ce)))) (q (q (ReplayFast.packedGroup 6 0x4c7d9469b9d0616ae0c78f6c8027409c00980451d0616ac80488dd1ff61c3c0208e4b000a196c0088185101a1e7c09f901508b2230446388f51282141c2cf8fe5096a4e1c80f45ab8026011c76680451d06409c32d8459118e25047b6878b0e6a1c441c88f448027409c32d8461118e2504401870f00261cd226ac5ab0d350c2e60d8f268027004481388030e1e196c23088c111ea0c2c08f8505026e13ec00981850ef215c480493c909aa1502314cba90f3113562e180110e1e196c23088c111ea047c282857120121d740b688c71282232c43d88552676045c2258ddd0bea4da439b8247037e1eb440b84d50f32062c1ec83d107ae384c140837108fe3b347a28ff31f9e18a434dcfe5183612c42598f27203e0c3c72546298bfe08bc30284c7014e4d146a6838b0889029e053805f092e18a400a44d5837e256c4aa88b3044a24bc4af80a709aa1a6c24b430ba04e200c38780130cb6118446389410022061474189130ef21cdc1859015027e302c8044913a04e200c38793fa8617167c3e98fe5203e306c25a8f270616392a401c013204e196c23088c71282230408b88cb0022377430185f50c023fec22b938d1e8a1c440718e831efe237429790090e6a40548138711002215c42b985ff0c061cdc2e4816318d5038e38888550cb6112c493811d0e6e1cd412381bf1e860dcc1b885c90b5e10240b58913122e226c458886d2a9e0174a5a4013a04e196c23088c71282232c42a88c1022e112c0088ddd0c0618040098ffb08ae4e347a282750e22038c80a880311ba3a0c493811d0e6a091c0ef837111f2172c39b48f98bfe180c2fa86010c0a36dc6c5816f2ac20384480886891bb14ac7bf4803802217fc301880d0c0240243ce88032b1a36ea401c5ff0c06180446e40e3a04e180c3008457271a3d1438888c71282232c42a865b002217fc07187cb1006149c804873511bb15c4ad348038c06180422b938d1e8a17fc7bf85f31d06076449340e3a04e180c3008457271a3d1438887368027409c32d8461118223d438785010a0e047c7418013202a3db48138011030a20343cf80e30ade402409fc5352791038e2ff86011b4a371c29a878b2011004e813865b08c2230447a870f0a0e047c7418e4d1e8a231c4a087370fae0e347c5401190063f9409f86971f66004c80a80e31ff6167c28f88dd204e1c3c2838011000a126442c939091bb038c7fd8013202a200c7f2859f1f6604fc28f8e4d1e8a568c1ca8e828a3f1a5c47c88fb11ba231c24c80032721038e09f8fb30c06180422b938d1e8a038c7418045023a3a4c9c840e3ab36038a009c51f00263fec29795cb1d05004e4018fe51bee004c5e888c10a3e04fc7d986570d2e113c5b595a31d0614d429c90270e1e24ac3348b9aab4737dc00880031d262f426fbcbd111824cec09f88031fca1a5c24c8df71d06572cad18ffaab973ecc0228bd111962154301860108ae4e3462f8f44ab47568c7f94df79bee147aa38c06b111d2f4609f8fb30cae116228fc13f1f66195c35a88110c0618047f9870117a251c4ad18ffb1efe147c741811908bd568e09f8fb30cae2dac27f84fd2b46384cae588c108b1572e09f8fb30cae200c7f28697089e180c302933b092e131c7e7940700d63c0444782710cd224aaad1c13f1f66195c4018fe50d2e113c30186050076259c460933b092e131c7e794071e0209c4a98c059105151c609f88031fca181424886fb1b012f4630286011afa17fc6d288111fe61c0462e413f9f662f44071813f0b1e402209fcbd1027e392c80f86030c0251c474180452a62115c9c68f45023a4f8aa98c56b096e14f2a38cdf717a1317e08e814297a3180c3008bd11ff63dfc28f932f1d06046481395991f6531762748da697a304fc725901f10063f942ff8601096e40542cf8bd1201236943048ff297a3200c7f2859f10063f9412085ff045e18043028da51afa3fcc26384eb1f9e51c45b6413fa03e200c7f28bd118ba40547d98041027e4cbc7fd859f18be54c4741553f87563d12a98d32f1ff6116c46088f5072a39347a2413f9f66010462e90150c061804a988ffb08ae4e342988f451d06047409f553181c631740ae84fb01c6163c29e4c5f818208bc11b8601026e079c105859f18bd31767d98c5d1d0600f43f6953f0a5a54c47fd553f807a17fc30085f303b22f3e5e7814698bb1fb407185ff0c0214e462e4bd1a04e54fc80a8bd12b463dfc7fd870f01c617fc3008fb30082196c23088c712821cdc3e58c5cab472f446fbc15d01c52f4681386030c023a0c01e8df708ae4e347a28fb3023a2f426fbd0271d0600f47fd811f028637dc7d9559b82ba3dfaa9fc8030b8654a606084ba9f1b0c4c76648038c06180430288031ff63e347418f7f025214ac29286390c7e12bc010888f09013e36a948e4b0c06180422a88031ff64e347a286051f1a407c35384b1095e3ecc80a802712c2149438f90269f1b54a47c68e4aaa53180c300845510063fec9c68f45023a12d480f8fb30cae117a401c8031c9612d480f8fb30cae54a4a0d8e82aa532dac30286011006392c05a84af0c6e2e6c2599015096a038c404858f2a521fec1cd87f49737180c30290091d162e6aa94d01f02ae319c3ec87d31f160e6c8134c678bfe18046338dab0b8e36c2a30c3970ff5200e4018e83180b) (ReplayFast.packedGroup 6 0x40242948ffb0386017423041c3813e004c05286030156180400a822f026e08dc054820b18d200442ff8c6d0ade40242948ffb023e3ecc72580410c42124428340a9813e004c05480108157005472580ab1f1902a629980a880bb232c42a805c8157004c5b580151c96004c0f283991f15029604f80130022029480a85390a663a0c054c5ab2011029e22d8fcd119502967d980151c96010404f80a508b6232c42a80130c0618042cf8ffb08ae4e342988f451d060474aca40a5802a392c00986030c0218147f28c1b1e4e02947fd871f0a4a009c25786a7014d029600a8e4b1fca306c79380a5202a12c4053c30f203d029600a8e4b1f66010422d88cb10aa01747418015180a392a02ec0151c963ecc02081e726d100567f98fb30026027c17190090a6e3a0c0228533202a116c46088f5267614a47fd811f00ba00547f2859f098e141c3138492802b3ecc009809f05c6402429b8e83008a14cc80a845b00ba230c47688c111ea232c00880a702da14a47fd811f089637742fa8c1b1e4e09cc05480ab0c4a11a42328507002a168c052886d04a6093c27940ab81523ecc30084b5203e195c60d8f270d3209cc4088701013e004c17190090a523fec05385371d060114299901508b601742a588c712322304008816d023e112c3978ddd0bfe17d430284d512561c5405581c30b9e362c12381df01c221b20e1c5f50c021814305892f12aa1e540e184e90b1a363a0e1c58d1b9102ae3008605099a140a054cfb30c0212d480f865718363c9c34c827310221c0404f801305c640242948ffb014e14dc74180450a66405422d805d0a96230c47688c71232230447a811f089637742fa86050152135449587150156182c0e1896f0a071bbc6c640ab8bfe17d430085cd1b8a1f44377896e8153152c312867108ca141c2d0896f0c161be4278405d9196230400880a702da027c00982e3201214cc80a85291ff6180c3028fcf280e3c0413880a90b3e13547f2876100ba24142a840a98c0a180c7e794071e0209c44638919118223d499d88cb0022029c0b68fb30026027c17190090a6e3a0c0228533202a14a47fd811f089637742fa85070c4e1c543898551120a240c02e8fe50926126407084c9015624cc436860b048e173a02ec6050c06501c78082710022029c0b68fb30026027c17190090a6e3a0c02285291ff6047c2258ddd0bea306c793847f00ba384c0c4805910da02a400a44d5814e027c00982e3201214cc80a85291ff63ecc225859f09fa3f9460d84b51e4e407c34c86571255029e7d98013013e0b8c80485371d06011429990150a523fec08f872f0022377440886010c0a13547f284b5016a407c2578ff30e024e4431b8db91182168c2d088cd11ea141431287130a063f3c447806b014d140e2ff86030bea11bc235806100be13342c685031b7e36f437c879512ae24c2281c25310da070a26acfb30026027c17190090a6e3a0c0228533202a14a47fd811f0b3e140c248c8fb13a50b8e7d982e3119621ec2d884911d9a011c26a45b18d36004226acfb30cbe027c0098011030a08f4117880d07360e543a782811eda11141e082b112e112461ce801285c73ecc009845b117e0b8a185c5732a89027e04f8fb2814f384c0c58f6c813f004c053809f008a0b8e0238f6b1d05029e32f8ecd0026004411e822f101a3db40538f4507820e741cc8e831f1611140c58e1305c60f341e98d1a85c710f468d8c9307560b6c78040a78726004a04fc013265e3fec04f811f02423a0c1ca8f44813f244c23088c105c62a947e780130c0615ac47a932f1ff611443008605014e35f454f8d9b0a0e038423387151052027c24880a901560c2a248c013265e3fec30086031b36152c008816d0c0a35f41298ddd0bea21b47f981c3899a182c4b7409f802218043018d9b02da094c6ee822f0bea405404f886d12524ff49478d54813f027c0558e4b09663f92053c91308c223041718aa51f9e004c9978ffb014e135400882e30bfe180c0c2859b181a004412988f5119a004c9978ffb08a237742fa8fe518363c9c13980e103861414312846f09221c54030935e8923004c30185c50e92368a0e1c45109fa1242053c91308c223041718aa51f9e004412980130c0615ac462937d26762334465932f1ff611446ee88110bea18043028d7b150e05b42a58ff30b6220a4236809d0386188c33880a71fca306c2578f270d4e0284052901f0e02392c1128d8109661be480a85a11265029e0e1801104a6004c9978ffb08a237742fa85a90b3e028c05390151c9621b425b896f2656407a2d8c013265e3fec30286031af6152c27e801102da2a1c12984511bba17d402f84691256135443682251252245c2d8859f0d2e4054307901f10361fb46c145b18f6237742fa8fe50b62306c3058f270d3a24ca26ac5a309aa4052185c30b1fc92e6e031867508d92a96009860300223db411e880d0c0a501c23f8f010786384c7f982c1031601647008e8309d60e54a9f8d2885c7004c2ff860300223db49978ffb08a218043028da51b3a35fc55284ff09fa12447e7940708fe3c0470982c11952062c1718b6b873a3a0a248c6010c0a119c2328829125602742488695095e3f92489c80d122617fc3018011201255143d18dae922740240088603101a15bc2b987a31b41200e2b98d888027)) (q (ReplayFast.packedGroup 6 0xa0400180050932189c2834a1d8c0218143a78d7c912f0b2c4894893925a287444b88710022194c47d84691f4a3bbc7ab83951e6a1c6409083ab06e22244449887f10ee0a5c0008280943b21c447d892d1f4a18143019407125a225c43882051c6e180430284b51f3a3e6425b8fad1f42167c2638ca10902121404c8537279124b644b80111227194ca4d48fb8a623dfa44bc2cb002121c605280110b4e39643298e71008e1184461882d1cee1f4632982cb1c1d16963008605016a12ba052c011014a1f5410185a70b4a2a9473c8e710ca212dc74284b31cea1a5c22886650726398c73282750e320484438886f112e23241b88967270a0eac6f182db1cb916961018e8904061f44008864f0b4e1f540528811096612dc73a8e711d0a1c0473b844f0d2e1bd41e386030c0a09c45498e5d098e16921e3c3c710dd1f4630186010e1e1c4473c8f911cc51a2e39a938f0d15080e3ea80a5096e004405287d511f619c450e839d04063ffc815870f08b2231c4a089128923501c172420380221f5405288fb143a204438084b3040619c4406879f125a124455587d1101a1e7c3ea8051002217fc30186050a9612042458e8b0c5a549404b828895573fb43878ff4925b180c30286690fa23a2c24047d1901217fc30085350be60e5c3fb449188961f447b98ff51fd61bd434b8aab1c361244496882d0d1204fc2a544918c0a2b5c54984910a952aae16c896729ca3e7a3e8c6f70896116446088c3105a1a242a587890a6a3d6c55587d0943b204438084b3002223ec338880d1f7211a47ab8fa51f3a3e8437a84510d2e0e743cf8fbf0f121c3c56b892b126a1a2247dc64d0ca23ee23eac2050b551f4634b892a827f069c09f469d86b62dc22d5ce471c6d09ce139864d2b55029640480a50d3a51842d546ef8cde344a2d5c69d014a16ac1ce86ef205640643ec87d08ddf1f543e987d70ddd1f5680b87d5072e3e1a2d5c69d014a20443818011101a0e743cf822f251e16ac37b902b1ede1e241ae8d788b572874117928f102209042ff86011b9637446bb85ab0a960d1446e8d0d11f6306c9a04a1da02e40647b486f70f1237422d5c5ab18e523ee11784c111f6080406886f7088a2e341ad8d7691f73f9c2cf8ffe8d3b39fc0528e850d3a3a243e988090fea081470f88fb143a171c5b580d11d0a0044408822f0e061bdc5c6835b251e35da5b5ce850022204438186f718e5287674280111022180438186f71b9523ee7428011102217fc38186f71b9d1a760528e8507320c6473540a5840a029470f84b5285a39d4158869d11f628747448011101208bc11b880d0716083473583f91cca11147814a1d80223a243278e610d4209cc22785a71cc61c44496882d1cca1e2434748fb840a387c25a8e750d3a39843508273089e00442d38809045e08dc1c983991cc60fec1068e6b1cca11141ef8a1d1cf223ec3288e70943b4cbc294874f1cfa1e4c62448fb82421c645dc469d8cc6202411b86a901660be447d83f707261a7247dc6a901660be4408841b05f51a76059951f0d5220243fc942b0d910296331881110120e5c05286a9073a1fe417dc7070d9102965cd83970022112c3288e47143a12d4a168007000a0e741c882fb1fc23c8c0528f8720323d04350871107be2ee217dc65111f6152c46e869d08b2230447a8b6b0f121c3c17d8f5a91f70ac413f8bd111f60bfc7964bd18ca2116446388c3128220b49a34b9b872e08dc40483f90022203478b8fad1eee0e741c88fbf0f3e1fe479a8f570fae0f7c3c48d46943b0e5c00894ef1c8e230446388c3096a50b447a8941105a0e741c882b1143a02947b490190f1241c250ec651143a152c46e8b6b0d3a1e2438787370fae3d4a5b5cfeb200a00547a54a1d8ca241c4ac886250cde504c0554205840a306c1898b6b06023a441cb8a1c96d70c047304aa58a5a4cba54fc86712dd2a1ea72907093a70c3c78b49138e6a1e247b745ab8b8e373a102c3130b560c6c1028ed3062e1bbe1cb8f8e840b244c39795290b5619c40608011102217fc406860113a61bbc18b8ea1040a1fcc2f985350f3a1c1c12085ff045e181408995251d69274e4048237101a014c1cb866305120e441fb872d13a6287618b83011e21274e40882410d520bd450e829d067d245e2638b9a922754a42d5831711f61be41ce8ea091f73b643e8c3971f251e560ec87cb0be51d863378059058a0a5237cc2050bfe180429c8c0e8ddf1e2474c469da00a1e247af469b8d520be2338c52f1efd182e337866d0b633a34a038eaa8b5739d42d58e77098e39dc060801110220904117860527e916ae7388041002219442308e730c0a180ca038e5d118620b42d38e77057e383a2d3c6030c0a19bc3368e5d0b4b501c73945a19b5236bc2e38c648a97152c3c487871ecd152e80987931ee5140e3c48f5a89ff20343cf44d589fe119c414449188fe3f542638ff488d3180c302866f0cda119677794071f310b8e2d385a5285d070e30186051df6501c7e440ab8c06181478494071fa902a630186012815029630186050cde19b404fcefd280e3f2a02ec6a90d9100562cf8e4c8027167c46088f51c9a0e5474a40118026005472580111d060e747c64011815602947d980151c96010404f8013002217fc301822f046e180409b80a9202a082c6348c6d0ade) (q (ReplayFast.packedGroup 6 0x16c676982cb0501167633293850386003c23182db0909113e410955084e73b140f48ea081c7038c16a82b105963a64332938481c7194423480e3014a0114230936d1185038e0e186512936194422c88c3105a4cc475a400f801e029474686531dce0b3c77785b12931003e0718f09001e3bbc2d8865108c2232c42a88fb11f23bec2ff860108be05140c281d904e64f243058efc84e7038c3ec8f0881c7003c77785b10ca21184463894101c63be447d88f91df61c3c22f8735030a1672007c00f1e0a070c77785b10ca2118446089271dfa038c77c88f91df614cc784870f04e63bcc46588552676045c4088241096e389c77b8ed50146131c77584970d2a1a8476e844f067e0bd2227c8fb07ba0fac1b98ee0801f038c77c81c31dde16c43288461118223e477d89271dfa14cc784870f04e63bcc466844d08d21a5c495800f089e254a139c1c3089a11a460d84b11dba09cc782492781c604dc2e185410fb3070c77785b10ca2118446088f52676038c77c88fb0fb23bcc2cf85070c4e113c24947d981c63be477785b10386194423088c11196215449388c526fa11342348c1b096a169476e8ef71e0a1a5413986f50d721c643ec8ee1071e3baa493c8fb2b2a389a071ceef0c0623ec47c8efb038611342ff86510b62038c99793c51e121c2ca09845f0ef23ada071c461118e250446588551182045c301860108ae4e34770827509f623ec6ea85f50a4e14a477e8f090e22038a47dc6030c02047c08e8ef91f223b8247cc1c30f0b15ac3bdc463090116c60228047014a3a32227c4c71ded09be3328d4683c70f04222897083bf00dcada41c38386194423240e3924e504c22f873706e2077c0f180e30b9623e20e1c46504de30340e185a7014a16c4227845e8b63062c5b545a78c0618142d8459d8ef24f220e1c26f181a00e4329859d0386169c228826f181a21e4464897508c9070e1378c0d00720b44301860108ae4e345e8877b01564cbc47d852910e23dc40c681c28ef7180c3008457271a2f445e3826f181a0b44ad68877128200e42278e5710ea20b443981170e22194c63484690bea1cd439b8f710f0a1decaa78f43113624c4378868c978f09bc60682d10c06180422b938d17a256b443b89410e22194c43888dd0e6a1e1c0e144658c0618142324aab8a524cba227c11f023a2aac2d3872b17a109be2278fc5089e3bc4408822f0e0e1bf41378f79088a344c75582db16d60b545e34d13889e3624137c44f04de0e647558469073621c40218ca09557180c3008119023e14942d3444f8c061814a038ef70dfa181430194071dde11fc0e1844f10e219440228461118620b423486890f262daa31ec4690fa1113e3028603280e09bc09b80a500263a3418a8f0484df34a431d86030c0a02ac327844f04de501c23f81c31dde1e1c31e8137014a2e6c746463d8156113c9bb8870889f180c300870f0e22169c9c68bd084df363c755826f1de201a4055864f1a5218f431d86390c6e11a46d18d13040a21c4555804b015216942d38fc308a224ac3508f19016600c408c8127089e2f42689cd8f1a263aaa6d1c8730c9e0b2c14080471f31363e7788d290c5a351e16d804d051134a6a388d2917a22e4c2d38b6b1a8e3aac052839301561e247cc870f0ca24dda6a3cb6b059e194ca38959d1f310aa608f82a89a5351c4778806908d22044120823d101a0dac5b583c1055a0abc15882db1d564d043298d47015634a408e8043050221cc43c88531b46169c38c844f06262aaa227cc1b1f86113c0598d8e9b474cbc2948143031e070a6c7c11704ea24ac1b986951e3534a677882db1d5608144388aab016634a46c4c3111ef1351e77882db0e5e0e941d08137040a2aac0598d298402025ca8c4d13808611a47e28ca18ca60b2c3e894c1050131b69a082ae97a3180c3028bd098d3180c3028dd7280e3752632c835109d302e0218142980b23149be86b88c171d242f944698cde19b45b58469014a3012234c66f0cda2dac23481c30f2620343d1823d0c0608bc3008605026e063c0d789db0c16047c08e85a7271a2f4679b94071dc1182e234866d0cde070c5b5818f0c3e31922d3c6030c0a3be4a038fc688d319bc3368b6b0c3e189460585a718d2182c0558789282611a2305cbd10cda302c2d38c690cde2dac30f846929a231a430f83930c1631ae167828098d301142344bd18cde19b45b58669047a20341e08c0b0b4e31ac7788bd1008600dc3058c6d1c052f46337866d16d6302c2d38c6b1de208f440683c10cd22f443058c6918db0b6c9e34c699816169c336866f16d631ac79b811d181a187c6344c6b8cde187c3018605280e11fc7708deb023a31a60c58c6588be11a25e8c66f0cda2dac1678bd0981b180c3028e03280e37aa605c66f0cda2dac09b8203180b182c1678bd1008e11a25e8c61f050221e446484690c3e11825cdc04728252dae30186051eb2501c773482f84de2ee44958005105d2b5e16895ac9557180c3028e3891274cb441f460b8c061814305401390e20294102801111f6224c75c8e23096a12dc7588ea71d8a19440098458943b02cc17b492d864a0a4a449c871040a0044449892d1c6e1de447d84b5096e3e747d28fad0b3e287425a8f9d0b3e11a432986030c0a3e842638f99280e3bbc15c868f126a24f499d88f510f6) (ReplayFast.packedGroup 6 0xcd416f8f37230d3c26033830306321bdc317880b0f3e3c24788919122d6453c059878905aa0bdc65d8f45866a0b7a784c28510161e7c18183190dee110c78482d5193632ec1e583d70f1232245da922702ea3bf41e14f0986060c6418d86f70c5e192c93490b3241202cc77e82f723b20c9415f8f3080cf110c31780670cca463c788917d05fe0b5421e915f01660bdc19a82df1ee2326a033c44310161e7c033918f22fa471c17f82d5087a1e248af8c9d1aea0b7c19a8f8680cf0a147c582ff100e1fdc22180671e460b547b68efd2431019e405879f100e1fdc2218633102620441ae835f06920d647a28f09162e31e464e81cb2a56096c075833507ee0bb4121812b050e0dd4018932300ce0f3c8f1927b1ed241527c5c80b0f3e110c96692730f120b541428f789f0f0d741a48ce29ef332ec1ae8c9c9ee31bf48d64f6d857e0b548f14f6b84b604527b4c03b112701643b0889300f13d161ae8f09263a327c2038c8c9e831c449fd4f318cde3cc279bc6fd0c5e192c7888303229e3bf4059914305ee19bc15f832523023cc6346893512764cb44648f2da6721182795c11706e53ca69d984bc9e4f3c8c1aa8d7708223152791ccbd081a326a78dc0411e333cac2304f119e220c6418b908c9e2341fc18d918e9dfb18bc3168efc9e130d741af8f05088a099c591841115f13c1664f841118493c0e12d810c9e03047447c4efd866a0aac01082f69df7201c1fa83f7066a02ec17b4ef9866a0bd277bc11d0e222ee2779cef306320bfc91d4ef3a57a0c0c90e4ef181a24fb498e8c9b1ddf0d7c58b44e380de138a775c65126e13b9e2b895c89dc3201c3834edd84a650da76ac27d29950e1632283849cdb193c73646ef857e1bba766c64d1f3d3ade02084609d431714a9e4e9780863dc2749c4eb2a0d3a3632895b89d175534aa34e8990325502742c24d2ac5056611481589d07561c999498d868e26326ddc24d1b752f462e38bd091bb15b446e4e7f80860a0273cc651284139d63378f289ce71644ac44e6b88624d8a4bcc82112f137760be8ddc9cc70b1474b4e61881255aa72ec52b277909ae135943e9caf0934a5c445d88961172728c2670c3524564138914840704dc1014e4f8a624f3a726c0ed2845392e0078f009c8f48e419391f89c73089c11981129c630404081902c9c570d141a18a08931b0d0c4c64e27803a007c9f34e238ca2259a70fd55b058e0b548204e178cb6118270ac04702ba118404d88cb05624002635c651008e31aa709c75f0765380e05980af268137de0e685bc9bd7097c30c4ddf9016201c39693e695cb0f5c1e58ae48d571aac2574ddd853e0f0a6ebc0770f3e19946eac2d32ab5137607286d709b905ce337829480db19f4156817300d9372e12881989b77171c30749278ada249a6dcc25704a230626d4c24f04a62e1a6a5cd4b0b8e31542748c4a9a97352c2748d688dc31b843244da38ba2127430d8227045616fc40388849b1f02cc17c4d8d821203bc0274d89900e1fd2694c60129e9344e1348112994b1ef41ba841b18d30fdc11883bc981f16343a787a497a306fc5554bc7849a07ba555c24d03e125d612594ba924f2084a9c48fb9fd6306c79648f98e220dc246ec82104a65334ab048d98a8e563a3ecc11f023a3cea3bdcca50ada32a22d8c6030c02038e38f8524802b00543bd81c2802b00542d88fb9002600540718ea7008611a46508fa08b63005407183151d4d1676263859f1b19038e05280e3002a2aac00781c31f4a047c1378dff006e3d5c0c595b510864d840a140e3802a003c071826f05ae37fa071c01501c60b2c74c40e3859e3a9a00ac651002a038c2d888d90fb20b3c2ce8ea11c46081401e81e5023e507a2cec651014a011408f84611182232c08b885511ba0e4c798859d1c551f6646c85b101c60054328800f0fb202943328045023e23ec23088cb10aa351c6fc859d1bbd1f6646c80e3002a23e43288045023e1184465885510f60a043ec48f9840a004c7118e31063e393a46cc015124e0e6447c80e3002a1944022811f08c2232c42a887b05022362493c87100261be426148fb8076070c3288e172b6923e61cc85b1059e038c00a86511c46081401e811f08c2232c42a88d9828a17fc30081d911b214cc60748dd823e1c6422f83cd06e1236671181e71d891f66711859d1d41182e1f583c08b6300542d883131c5916c600a8e2d01c61944102803d023e118446588551d320e647a9859d83ca0512071c015155638fc0718f5e84e723fc4aa40e3840a00f43288461119621ec42a8273059e038a139c03d0502038e75c839907263e0479d81e511b100560e18aab002a038c02282730ca21184461882d05aa3e547f64273802a2aac7af40e38ca217fc30180a510e2237429b8eb91ebe011c16782812b7256cc3bc8e09034e166a00ac59d01c6070c3288273056216c4022811f08c2230446588f510aa21ec0a282811da612d425b80148b6319442ff860310e2004c29b8ed3008e0a04adc88790ef221142cd8185034e56f470a42738b3a038c0e18651045e09cc43880130a6e0e6c1ca8ed31ede11147a38047059e324c38c8121050256e41e58e5084e716740718651008a047c23088c1119623d442a887b028a16c425a84b70c160a0400aceb11d8a09cc00a838f1d29182e16582d51d31))))) (q (q (q (ReplayFast.packedGroup 6 0x31a4a0483551ab2130c25e85d5017a12baa04cc9b19122ed465b882302d615cca26407380da019c039936d80924a3caac82632812251a039c06700da4db477793630212042c7e180731f863bbc333809529ea1d347bc4073864a0124319864b0c5a204c408917d22f60c0c8a68efd0166407c8a08243057e19bc0bf807322de1a340318935265a05ca9b6c62d10164db49479559083e542c7c7536d8716202c332879f009218cc77793630212042c9b680c910262044405954d203e0efc121932312e15536403881110163a0c0349554a6db3bbc0858109101619943cf8f7926c60e2c024807707fa18cc317862d10262044634936d1e6e407c1df8d8f0166090c20d841902ce4c8c0bf8073090215aca5d954197d60d545da54bb9c62326c6b08c551a4635dc1238817033a49fc42b82bf11320ed29b6ceef10160124319880710223a0c03480c92aa938c6411944c80db019c036936d1c61509e6858347171538c671895591f1e0c943259541269a4234745953f05a63bf4a5d87610cde4cb449a868d06be1bdca13554596420d7c65d55418cca202caac928f0452098c3cf95412a7a104c7945541aa8a551c1ab8bb519760f44aa08c88aa8f2c7c5c583d915e555161af835916422b841e88b132a830e2c1e0553daa7a42fc1809218a543430418d92a0aa7f552c8be553d86360c0c84d4e3182223bbc81d82e5066a0a14846406d80ce01b49b68e30a07f0d7c1a48b3115f62b8c597933316692c6e1af8359163538c6405862d251e556412e8f8f2a160c94115862f1f8640fc71883392073104c6c74e318c5e3bf47189039163d542e114805101aa3fec1c5802107820ab2036c06d26db0a14173503ba6da0d741af8349165131a6988928b0dee4a22151cc9109d23262036c06700da3bbc9b180eb07fa18cc4058115091615ac63489590546375e064955698d303ac08a825b04c23e2c19280f71f86199c242929118d225c48b6903b2ab645ec7b4914098d3375c3a293dd28c101b69b18eef0c66202c0288397071601b440586650f3e0e2c7778f8b0c5e31a2a84cc552a0f113c6b454f5a77a0d541ec8beaa77b2ed41eb8c9aa0a701c41564c699dde4d8c075832501ee0ff4242848b022a15ac114825b078225c49488f371b1e106c63493bd28c253d482982bf208953d616b82bd23c1518664d8cb71852518465e4c69a53a415493d8c691ed2478a9eecbb519360f24644406d84c252340364f799ef20d541ac8d74a77b0d741ac86b7193d42369de908ca7334f7447c4fe18c5e18b49cc8fe102255136128944ca96b52d48cc54e5a2a60c0c8ce54cd9a1a0d1c5c648d581622352a65d519040e12e2a60cd8f082a4d2aa5fcb8b06b635d2a5dd14b063641da9c1cbb5197615c46584f719ee23a2a7c7d38306be0d241ac8b109ddf3e3c4bb835d1ddd4fd69c693f5297202cc20a9518a97346b418d9086a96b0c0c8a854858bb61fd2a30c5cb1ec94d8e9b1945586ba0d241ac8c78a8771f2c39b5437a70e36caa05c1d707f540e681c82d72717502c8e15363a6c6326c1a28c80a08301d41555037a06e0afc820407da71601f2a13cf692331508e2b98af29c63040c71883352071504e8dd830322b142368af83012119502e181915ca7eb46b49c6831b1b1e421a804c0ef20114fb6655835716e140fe317864b207e46ac9d4914505ae4f3e337876110fa1a32718ce310206287481cd043060640e29dec31b060641e29d4d1ad271a0c6c19a8a1d210d471e4118251238d4e3e1ad8d4f09d635ba9c6d1ad0606455a9c3cbff0ae636b2473c35b1ade353c6ba825501ba13ac41084db11ce184a80fc233203e0ce29c1d383163e0d0c5995383868e0d5c640537795e60d1c5e25371a6e208e4a8553719026204440582432a120f129b6d5d92ba54d8e1aa834319c13e3e7c78977163d4d7e2ea850b0a75224e01b889280e71ba4409881108fa01bc0108072a68f20fc03c532b8dee4b5a899d32b22654cce2b9844ea6634bac37b92eca6571bf437d913aa26744cc37b91309baf202c6eb8e1ea5ef561442b52278ebe05aca17521d9042094c2b9861291ab07dc06a407380e652949c1833880cb0194ab34841910623544204fcf84ae3f3a8e3d54f2b0611028c8c80b0e9a1e7a7c5c2690c5e18b430e8f8aa04f03844a54fc39ee23f0c8e1501f87da02eca525015855a0ce27b8c6f71ee101b64098807102206ac9ea806d202940660769414a02f02c41fd501584724c8c804c0b306713fee11581fb26960ce27f9d4270c253f9611c810c9fc303b43754f65a7fa3d9448a4fcf904e52fc48a4fcda76a01e27e5d28b0f124bda7e4c7b328713e2ea4286ea9de317ac3fa4c6985ae4ea2033c0671de20c648c6830306320c6c221862f100e202c332879f24e2432c9118d8f01660bdc19a91ed05763e2c7e482851ef20f2c644837518d13f261428c9a9f170c647c546298c52184a7e3c75f0f312f5e490875f17ad3f0e37d91aa9f67040c8c34f9fa87620ea7c7c35b06ae326a5d4cba90c253e360e583f69f171bec95d4f6da8aa0ce2778c06725923db48e18285253a10f422188070fee0c5c17f90e7248a3bf490182bb1de23c127b6c6652385250e37f879912ae250a79bc0eb06713c264918945928a1bfa033c62f00ce0c641818f090cca3c448a780b305ee) (ReplayFast.packedGroup 6 0x4d6c612891d123e238c43184db043a1b1c64f8f051d095136126840528a517a640383fd08161fe42f48b0aa86710343638b8ca8132d041ad8d22a7eb209ca2b8914a7bb35d45f58d6f277320849ab53718eba15429abc25326ad4d6e4128612819b18d431980cca6af553c2b994bca64f4d8c95dc0670cc60b9a92fd25f06920d745de525f97d60d145e24f098ade367a0cfc75f07a21e62039c8251e12184a033c635033e01cc033827f2467025c17351018eae199a097c12f0485417e9ab88b69c8f4d6c0ce4af99c8e1bec90183272489182e2749536833f01cc033827f033e4c6c57c82e705be182c19a822920034a3c81d4fe1833a4d6c3cb4f6d820606727a2c18107853c3e7a290e6833f01cc15880670c5e18b47f0943120023c3c188831505fa3db43758a1d26ee4914262864b033e48ec461882d11da1a4cae284f1246615cc23f923ea00301cc0338fe10c5e3c3c0248311062a0bf480092bd298248ea800c6fd261a53049224fe19fc201cc82f903b00ce0bf418a83111edb0ac480083250c96497c19b8f6d220247ba92fd1d1248a3cc491650018562192c19a819f245a232c0239000a0bf019c03983150562192ca4d92d70dfa4b827f0c07300ce3c3e13f82e6833f38849164107a64e041a0bfc6751e1d01ce039817f033e099c7f04efd8496103c4b4419f82fe019c0cf806726c60c540bf807300ce09fc325832526360c4c77e909920be43547988e8aa0bf0c4c07586e90226437413482a2a097096c089417f80e6556403382fd062a01cc825807302fe019c18a831120be326c13480c101a2513ca3c8c290b86174465e824b196a2074893c1bf2912543a82fc07302fe0d7482ed44f0bbe324a0bfc06705fa0c54039817f20970b2c15982c92096032402492030c665532825d04f1dfa412a0bfc06700e64d8c82e905f224e0bf41888c2924be326c65b882701d618cc40988110192033c95d901f294a4dc4121816702fe4c8c6588bb527ba15bca51944ca577033c06480c10c66204c4038811022a3a0c03493250062090c69481cf196a520c647525f84c22ed40858229196e4d8c64d905f01d60bf418a831101ee192c40580c924be3cdca5283eb078a32249ee816b122a22e442d92bb275254ec2b5848aa75300e402c938baaee01e295dd3dd23c5497e3258efd209e00e4a4c922ca24f1ba417e831506220d741ac82a3193230944129127049a03ac06086331026201c40880c9019e497c145901f294a4dc41218c8702ce4c8c0bf8bab192a15bc3b195510c26325c49089010a9e13ec2e084b32add497e91d8efd23f5449e317880b045248ec77e8d8f07d647ec1e2925f190e0eac945505fa6c61ba419282fd062a0c449128efd23de0acc82f864b22034ac479892c8a0bf4af4151c35d054541760688072953f17dc54f8e84a02b1eb44984e899d124c3495d4e898dee1bf495e407380ce01cc744819f85660c5498d83131dfa42620cdc19f042e066a7a2c6fd21b93a267c786e91dde110c223928f048a097430ac3fd1dde104c210861508de0c54189835f162a2c7459188252abd2be6188831506264332039c07300cd21de2e58e5728823a220f9c5cb1cae4d440f940739dde110c9478f8f0826107c122842107fa4db422386e900e6185416382c9062a415230acca3163e32f46478c29196e0c541c6c4eb067b1ebc2e5944280e73bbc221928f0452202c7c7822b0c5e104c6c7807307820e341d4936d0876192c1ac861510f221dc46488a51c420cf437d8af8867b49ec82f833d22592be643c887711922294710927520ba449c19ec18b07b501ce19c881300e6005c19e461585020bf4880446f86b20d7c57c40738c5e18b4039841f2982035401080ef202901ce4098445263a08ac9a580d50672008419e406da80e01bc19c406780ce01b40398615251e08a4142846f211a0b7c305c62f0c5a202c03483351df2182c157446f850a18bc024955929824a3c12e94b50cce4e2c16f8947016a009c0108229044e111c15893f51f8612e43f88f450fe25024318864b0c5a201c4058757071e17cc1e085c1055e4ee437485452a4a1e4ca09847f29ca5714336893512762334464846f232300042304f458c62201c40587a30e9616149dc85c10be5370e6e68c1d0ade370a30ac07300da025c30a8073050a42347a2903aa02f02f425e461580e601b404b806700da01cc142861495cb0d741af8b548ea70d741af8b5e8c2b40ec16f83352812185414c862f1f864ea404c866720761ba440391910ea60e3c572861b0966081ca659017084d2b969c7952515ca2d72a04d17d242b0c0c8a6461583f6251c05a8027045240ec37486311016026413684b90ba218542ef852309021594a034ffb839e01fa7b8c30324293db64098811203e01247fd94330dd218cc3178807067202cc9a594cb0062081c25781310b7901ce03680670c5e01cca048447251e556411582631f1e3db47c7953f0dd23a2c7b882d519462c7c65b84eb29713db60268d250136104c7b65409a6c63bbca04908d1d1654fc77e82d501d63f0c089826112b24f72a04ceef101619943cf838b2812542c1df809512e1542e4058eef26c603ac40388111d060f041148112a813202c332879f1ef20e2c777936301d61ba41fe862f2a7a3bf41df81132a7a3bbc03b826104d2)) (q (ReplayFast.packedGroup 6 0x18540338661019a4c9ca8581850cc618bc81f950707ca0f641e88c8887cb15cc41082530bee1ba4192864b0d960f94ac18b1f168210bc3af86c7171a16b449089310c1e1ebc2e58b4d263e2c2a2d6c16b10b6255c50c819c87cb094c2fb88210ae6184c490891d1136255c77b8c8919462c7c50a842f02d654dc9ab8fc70ebe037474987cb1c261d843cb892f106e1a7c38888810b5a0f943da4ef784a620842b986131242255c1ab8b412a6e286616b8fc6942b094c41085730c262474471892112ae226c2fb8c891946286450a8b1f197a10bc0b593571f8e1d7c06e84d91fe6384c33787972b0a24bc34f8ef6a07f1ba435a8443251e0ff42098421083e256477c903f2a8e0d5cac18c8f197a0cf4614503fa51e089c22183fd100e50cca3084b7096a4db42df955b091632d465d8c290ad6113a30ac0670cc20334993950b030a198c31a86330c5e18b4403880b0c2a1bac7c782e705be110c947808501220ff4209841f044e08ac157955505ea25e625080bf018212dc2df903e8c2b019c33093272a16198c30a89792b0e0b7c19a956706be2e1c1e88b3eaacf198cab3958cab0f0d64aa049798c2a1ba4a8580cd00ce198c35a86cb2b0e110c1fe84130842107cac882df0516565427786fd2a4a13a44bc8b3cab2b094c1af9595169e2e3c19e8b0cab2b0f442b98afd168a01cc3c48876ab2354fc1ac83d106be2c4aac3c6150dd2542c03386632b2213bca9284e906b215cc58c8b3d2b0e0872ac8c6150dd20c94a8580670cc61ad4365958905be0cd4ac6d17305fa4842ac4c253104a54fc1ac85732a8a26841af8b1302d6182c9ab889391263fca30ac6e92a16033403386630cc21ad436592bb264e110c947953f083e09141ac86152a8255142b984e9134245cc3c491aeab0f01dc173558386ae55de2758ca2aad70c4c87453efa7de1842ab3c6fd242e0bf48bd5563a2c20c04847555786ae2c2aaa6c357170955161af8b18aa830d7c58e553f86b25512a85d55901994d469a8860e996715bc659550799760d5c5c554e587120e92a68d0db0f12437aa34cb7f068e3402a30d43320fa0bf484d543386260c048a653bd970a0d1c682535b96160d1c61d532790161e7a96cc34906be2cd2420c34906be2c922f4c35f06922cc2110c84102fd08760b5881f2a6e54ec37e885d12b63f1a066c21d044217a477780cd012a5502066c5e926c63bbc07580672946019c330880b0f3e0332723c25b28d1033672385e91dde0874040818526c603ac110807700ce198440983551ef24ef465b857325b205b465880cd1852102ca3052d98ae638c43638f229c8f08742f48eef26c61ba4075822100ce528c330880b0f3e35bc1298081030a01dc330862d1ef253d42b988211c8e11f46b0816d0eba54ec42b885b11fe248424086c70a9e183c2cd8d7709f6170c2e5854102c63152723c573007e15ec6ac45e98442087404b80990bd231ae579835b17d517a6033866110161e7c10e80972076088403b80670cc61984a5f8c6b06b64b6472385e9264e250c5b853278ad61604718816d16f1391e1ad8097207601dc3318e4702d64aec5a04e4786b62e142b994331c6131ae110821d012e52fc03b80670cc64c9ca1e8c5518d615ac4a18d5898d7025c5ae903b0dd2353c3318e4700ee4d6c635824f01ba17f4217816b033a215c41b81bf1ad250962e88616a6b716246ac532796ba40ec37494bf1ade4e3ca9b8c6a8bd310342f48b8ca5b34aec8d4c3d7079234ba7c5c3172111391e1e88c6b85be0a64691416982d20672417c5cb081e3d92110c35d105e3bbc9b180eb0dd2087403386611016528c3cf8359193202545d58c9d0ae60d6464e80951756324433086b50d963264151825300e64d6c48e88e318d6120403b86cb08c6136c97782210f125092635c077193a02545d58c990cc619843258e47192a05b4a128789235e4b6402394d118d5391e2bd8c92819b096c0668112934313a4039c25300e520be1ae882e9287177c30b482f9f16019c330880b105e164c3ce482fa64e40ec3748f8b043a01dc03386630d6a192c365809906be1d4c5a98ae9103e17f4363943d1602091c4a1882f0dfa4aec59d816b07a2391c7e3482f9602091c5b082b1257620bc59d49438ad6185c2ef8ae4905f0f443af816b085e207c4d08943033a1a0c42b885d11325614497895b1c261eb43d587a90f2e2d6441787cd0ba246a2a69c31321b14c9e7c580670c5e18b499386eb01d6528a0cdc90310ba153c0cd84fb026e15024a1c81f1285532e16f916d066a0bf490554a39a2612dca27532784d203b4a6981129f17087403386630cc2202c7c593270f3e1d4a993c35f06ba2d6c81d86e916a601dc993809915d14c9e274903b06be0d74a9b8b3b25770a6416f4f8b812e087695d8eef1f16528c10e932725763bbc075806706aa1984a0a81150916096c2b58c2908164ef4a30c6c728c14ef640593bd0f3e3de2a5ec375173d528e95d8eef1f16019c330880b0f3e08746b7932725763bbc0758067100e3de40889415022a1b1c06884b7096a03045f582271aee31542df85730822541a10ec35d0439526611883c4a8af05ac709421da5763bbc7c58359264e4aec77786e900ce0a8c10e8c98a8a70dac709421d8dd2324407586cb02220454242848b0182091412d84630ad6) (q (ReplayFast.packedGroup 6 0x267ab15c6df1016569c250906d2c4f589c53e962986b626cab13c35d2c4b0d7c4d155138dbe019ca89956720da5564a9fd53f14fa0d5450d553f86b20d74505551380ce544c36f8eef00ce007413d8279005209dc19c822b088a107c21080d52bda32f2a89d06d08a64fb69e68484894309ec13c827d2a2511be23784a0964754fca8343e587ca0d641af8b2296372c6c9f65623822a044411c80cf0aca143cab656218192044ab0fc0992ae552360ba948d03560e44173561d829606aab05c25509d6184aa51c3fb0466528c384428f8db2201c1be960a83731d7c0b58431102e091c44c8837125e553c70981b9051d586e0b5875f17b9586606885f12af607240e3807f16f5585e9c28289009a0442b0ac1812b35584e12d950482fb0f041df817d05555846acd8229047205e4b07c1150226032403f560d839610641fc560b87f20fd40e982f69de354741fd473f8e7e201c7785609812e122ab03c5cb0b5a2484307550581a217b408881131c725414105804b2ad9581611c81129de31b1477855cb8d6a1c22a7dc4fb2b954056a7d90148443575c110560386d65752a71c82129c55806acd93e6abff14342b255fd88260fe4afdc22708890fe636c880707ee0fe413e837d05ee00ac9f355f984720452afbc80b2beb1d243cf55f38b26212aaf8c511093a16e2af7c57304a617dc3af816b085e207c2e5860f1242247442d889b2b0a24bc0cc8e132a9e1ea409c803706e6016403c8845112957b635186c8abd709e413e83beabd31ab450e55e7900e17ac3fc55e5ab0a1ebc20489650fbd578eaac9362aaaf202caf146e588e2555a370c6e50dc1578e94782292b3524fe405893eabc3170c3fc53a5abae24822bfc57f2749577e1be83f6abbb088426d55db8bce513a6fbc5111bed4de699193789ca3177c72855d9812e1872aebc95729f61cbca9c49438b12250a1dbc4fb076e1cb2ae4c2992b915756403880b0a1a1d0c39655d38a221cb2ae8c09709221212ae6c299078a3cdc1c18d8eab971cbc39643b786d60df41db8d8f05163cdaae4c379077d571e04b82e4ab73115c2298560ab6b05ac10e8893a6ae224c7e34efb86fa3beaad9c27d08ae1cac32455ad901616343d155ab8f5e06f4a1755a7a51e0a644ac55a3901656762c287a2aa6f08a494754e3a6ae538ca9b559b86f20f02a7dc76302de201c4058901113653eaacac379291956461c183f6ab1b08a408a55878b12212aab3c27b04f23cdaa6dc57b29b553ee2a794fb09f60dac39653a58a1a4e92aadc5930369555e2bd850d0ac1551e39c879eaa171cf499354db8a1a4d9aa34c4210885387e3aa87f89bab375470f538d84ca51a291fd23f06860d146495179a2f24e3263ccc79068e337aa65c5db0b7d51a62ca9348a86750cc1a28343193d50ce67283551909504e2e082310ad145e618a9178a07f40fca09536d90c6513298dc16d0eba38f282fc817081a094482f8968a47f33641aa8c7ca2f348ec17e91aca11b45e41a1908ca2f3337c1aa8c7e92d310341eb8968a2eb536cac051718f5e24c25d3cba706aa0d0c5de4ba7974e0d145d5508d868a3262824d04906aa0d0c671504999060d1464e503f85fa0c5491f501985960acc824428f8f560a3c5dc4ef79dee46ac15991f89df306f49134ef785960afc8a24e15837a05ac9a242c985ae0af41649148997b4c6c8464c7996b60d145984c1f95c60d145744bddab8e1e5a50cc75f2b0928562b988210c2525e63618708910322044bc835506862ca24bcc88116220d1458b488186ae0d6c1a38c7880cf019c38486c300cd1f8e12388170b9615cc375d4db0fc5033604a901880cf0334a188066817f553465b40678dd602fc06680670cc619849938c1d2ab21b2c579937706ae2ed495d8443088e2f4c1fe84130842107c60b842f0ebe2f7460f8ba1104206f43d780c3153d1bae0669431019a556437547b586b20d245d346eb817e033403386630d6a18b434f86eb05ce0b7c2218447251e02141fe84130842107c12282af0dd20d7c5788ae715ee2b7c57587af0b9613a4a2146eb817e1a7c0338661019a4c9c33186350c6618bc31688071016110c223928f07fa104c20f8227045208ac1e183c11df20ddc95d8ddd05ce1bac048897900611a7e1ac835f15c118560b7854e8b3b4024a5240bf819a111c05f44a1aaae30a21f2ccbd06ae2e3205fd50b019a019c33186610c6a18cc317862d100e202c993861507ca1bac7c793bd284e0b9c16f857308864a3c042809107fa104c20f822704560abcaaa82f5094202fc06084b70b7e4d6c227946887cb18540338661019a4c9ca8586630dd20f945c28d912a9a373412785fd01ba32dc95d82df088634b41458413083e10bc0b5954f1a8631bc44e81bd04490f96374861500ce198406693272a16198c35a85f704a60f9495d82e7088601dc1fe84130842107c1c6842f02d616745c595251b2e374463880dd1cae030c0ed81f28b3b019c35a950b0c2a1ba41298663019a0f9495d844307fa104c210841f071a15cc1e8859c871b2d046958d311a2a0e34621459daa16019c33080cd0c2a1ba433183e525760b9c221928f044e107c20982df066a024404281850c62192c4039461299600fcac684b7096a546423f85bf004e0e241d281650a5638548ba917922e216748b743e584a6) (ReplayFast.packedGroup 6 0x1cc412835d03b603aca8986470c8a1b7c37481f31ef2354404b84e9076e239c62b87410222153c1fe841b1a7206f41e78d5a8a9f201c3fb84b70ff10f3e2f581150222089c06091131ad6171caa89307031a41821dbc35d03e601cca8981db0dbe3de43748d5109d2025c12980eb100e35e435b8f6b18ae10442e58ea1288635ac3d78d3906fa075c172833507f50cf618a82fd220d0a8e2ea85bc80e720941ae835903b603aca8986470c8a1ba4365833d00e607cc5e68be117561d7c274809705460f3c5f7874111ce2e544f6824d085e17dc365861312422474480889b125e1d0407586e3100e202c30a811117ca05bc1db854e879f1a0c1e74877883225da341c6b7104a104472b887712461e244a242a383b60d64039835d03e62eac04b86e917c213a419e8bcd104a03aca8986470c8a0a8c3a088e7172a1a0c4f6c56d17c62f94af388e32ba91a0e126875f085e17dc40386cb0c26248448e95d7125e2f9430ac115044e18545f387b313da2f6230ac5170bb616f2151c80710162fbc15183cf9ed62e52151c6b7049a104443b85cb1d42510c3978be70f5e2f8c34f8bd880e70cf4412835d06b2076c07595130c0e1b7c37482530ae607cc03986fd09d20a8c68c809707a23f1c08a895b044e096c492860f0b86352c8898d4880e707cc19e835d06b2076c07b95130c8e191436f86e30dd20c941e780970c2a0f4403983fd05ca3bec6888407080a349c4738c4080e70f4404b835d0c8e1914033868311ce31040398d1a93db0df45cf40738e820f441298a15123e218c48e8573104a0d742fb86cb2bce106c68889ed00e61ad418d8d890b8651324f6c42d100e1b2c405878105ce24bc1c587b30e5a144468f468387a2025c2b986cb2bda349c35b807305ce4af41cc8fca8c2b076c19286e901ee0d641ae833d03e60f3c04b88252a261a0c30a89e984a6285449089570ae62094ada48e7884a586230ac7411a36579c30a88e387160b9a30ac6152baa3472341c09704a62854490882506ba03ac38586df0dc6019c40386cb2bda238c1fe831905fe239c341825b021a25dc6c7921892ef0df47c648e78ae610142088d3b1a4e0df4aeb88e71ac9238e1ae80eb01ee1c2c36588e31ed61a0a3d5c5d91bed1a0e1298a151242255c44d891d0ae620942fb8c4113da27a462c842f0ebe05ac7e38e13125e56147f986830d0a04743d58bb891c7094c50a8921113615cc412835d11c6349c0b595d71c2635941b588e7abaa3572471c253142a247c4a78573104a0d741ac86cb0d6e21dc2e58ea10e5e560444995ef0439224e403880b1a36347c688869f8a220df439643cf84a6285449089570ae620946488c87079e182c0b58892867b0d741ac81db2a261b8c405869f2ab20cf45d5469f904a0d741ac95130c0e17dc37488070d96202c12981f32b920de41518a15123a0efcacd936b066a08c464a83fb0eba2374646958509f6327c3a0872c8c2b094c50a892112ae15cc403880b11ba53eca9c433d812e08860758115022208a4ae641f3aab2076e30385f70dbe1ba419e8221297e541ca928d971716307494784432b4e037412a825d07fa34bc638842f02d6030c20984211a8a37440de881b0b9607cc72b9345031a076a110c33d2a261b7c37488070d96202c4108c8904422bcc5e98bf506b61d7c5f5928f0886089c114825d07fa2e84061838d2c163a4c2278921091a304448085c109f6145c30a8c08871b181c2b5856d270e57fc60442219912208419e95130dbe201c1298573071a25dca0483d1044205ac5ae8b710e86239c45c892112d224549fe8b8d07fa57821c6c5731912208419e95130bee1b7c3658443071a2d04217875f07a205ac5b884130842239c5a6917117190e3622183fd251e09742b9825310421b7c374841308420e341e8816b0ebe15cc41085f70dbe1ba4365869f29c613ac0818d3d1b324bdca9d438d9a56310c1c68d151a62582c18193648d3f1b7c37488e32b190cf630386df0dd20d7c34f87532a4a2bd4947844304a609741fe8b0d082610845a7833d171d1a7e1af835d0dd21a7c5748aeb251e110c274824504ba2b7c1fe841308422b9c19e8af68d3f32241af835d0dbe1ba434f8eef16a62cec27494e28d3f094c644835f0dd24a3c221825d07fa1a7c1e8841308422cf234fc44307fa4a3c12e857304a632241af83590dd21b2c34f841308422cf410e94e309d22c0caf78b68967b2cf457e8b39168a13a419ec6b706793226a8986df10163224ae48eee9913555ca8948e78ebe226caeb83b32c062de2110c8210c0e1b7c37483250d960d6c12a938f17d64f7450a8573124208844734bd78af6143429d853d0e5e04dcb0d48e38ae6208436f86e9064a1b2c1ab960b11c64e9464448e38ae62084ac183572c160374644891d26ae238caee469f8dbe2c8c41086e9064a1b2c1ac835f2a8a1a7c58984e904a615ccac48a150dee2f5aac6cca306ae2d92a9ec9c707a2290aa89d5132a7a025c033956720da03ac374880b2b1a5742b15c59b0905563622984572b1a15a2a9ec6df00ce58acb17906d2c6254f4b19835f14a20f444ec5633932a0f444c3553d803e00ac36f9627251e097406a84430dc6019c209842105f257b4a9e563195b20d7c4db562f84f609e419c822b251e58b6b1689b106b629eab16c35d06be)))) (q (q (ReplayFast.packedGroup 6 0x76c10e83d10766330210ec07303e60d241ae822103b608742f48c2e8c3b0c0c85345e986ba0d245138a250dda239c9b1421d80e607cc1a4835d0442076c66c85e919821d54af383fd06ba0d24671881f19be33642b9821d00ee289c512835f06b227a4274811119ae0304a37955119b917a603981f303b60ece3769363101637741ae8349144e289404b83b2844301cc0ed82212ab23e1a110c1f3069201cc1ae81db0442561c66c450d8d5a0bd20f9c07303e5088603386ed2bda01cc0ed834906ba07cc66f822119c90ece6eb811084431bb49b1809706920d7435b857304a6207c08880c101a230bc20885cb089e522c66c8cdd199a1754a3392f109d2335a0f9d55903b71bb481d92d903b6111c2f441db8dda40eca34857304a60d7c1a48b370dda40ec1af834903b650d457d41db8d6e207c376903b06be0d2420885cb0c1e247c221894f0826560459340738dbe01cc0f981db04422fac60b835b06aa2bccaec8bb48443076c0f9807306b20d741af8bab17d2576457441db83b61874a53861d03b614340f980730dbe019c6e68d6f06aa32dcab386df159e41b434e87512bce0ff4411825107ae110445c889b0dbe025c07586e3101604541108111044e34b4064875f02d6471c1d9828b06d62e7ca52469d8dbe36b230ec50d03e601cc36f861d0c2903ce01080f3294918764a186df0d3a1b7c6ac46159ade0d6c5c241db83e61b7c30a86ab0f9a1b7c0f9850d0c2a1aac491835507ae212caec856b0b0218747918cb100ee076a491c6df2b0e3562355c6150dbe1434355835b12862dc2355c61512861b7c28681f31ab1185628681f300e61b7c0338dcd159e2b346e78d6f102e41b4206842b06b60d541eb8251170a32dc22088b51b5a03ac36f86e91b2217f440b86e30d96202c04b81150442089c696875f125e1eb428a8dc48a1b185435594a700ce1aacab3835d03e601cc53c906d1ae2207c1ac8c990c2a248c2f5956714f21d4407586e31016025c1108111022a348406480cf048a089c4a2856b0ae214ec2868d5e928b444c6b383d10ebe10bc3748d4d0bfa1b2c5eb8d5f2bae25145cf89310f6634d2491c35d03e601cc6ab46ab86be0d740f9807316b6250c0f98ae48c2b0d741ac81f300e6185435595db1932096c07595208d5707cc1ae835f0c2a01cca1e8b5a8d3f101c43b8b468c2b0d741ac81f300e6019c30a95670d56561c3748807101635c46298a79193235346b9881f082241b42fe86b70e86572469083d102d6248c3d787ad1a6a1a7c6b349238ebe10bc40386cb101624bc498896511361f8470985c906d6574c6b347cdabb23de2355c07303e60d641ae86151aae576482e461580ce1b7caf6835f06ba07cc03986e9100e1b2c40587531dde589cb168b5316b62d84580881f20da17f435b841115ca1d0cae48b3b085e1d7c1e8816b0bbe1854213837d0e5a57542888b5716b215c480a4615a59a4b1c3af842f100e1b2c40585c90f9a2d6449885111136514c39641f3aab207cc03986df0c2a111c60b461583e601cc1af83cf888e2bc20f9c6df00e607cc1e784471b990f3eaac835f03e601cc2238b8683e750d4aac946903e601cc22386df0dd21b2c05f8c6f1b22373c5c295a7048e17f440b80dd1a5a110c217875f02d6104cad58d4283e755641af807303e60f3c22389ac83e707ccad3881f06be01cc37486cb088e4a3c2218b63167e089c12e83fd0842104c2fe875f16122e245a595850d6e1ebc4b287e10b8617245b7911316f914562ea9112879f0d7c039806720da0e3622389ae83e70d6403984472a81076e0b68e30833701449a540738dbe1b8c405951303b603ac039819b183a20840f98beb06aa2ed404b8221022a04445e982270452096c06083cb071a2e8420595511eca30442e1911317fd066e03981db01d6544c36f8807101607cc0cd8d751ef2025cae491a9022a0444113825b018231c420589151b6622ec4328bd11b92144488984b30b81066e0f9807303b6544c36f85730a2a025ca7a819b012e201c4088e831e6e019c04582890dbe53d4040807701d6191c32286e310260f3c08580d10192363c7b0803106fa073c1cf957f173e0ff40b3817b29750f3e04b880710223a0c79b80670dbe022c14486e3079e0edca7086c90fe6106c9d984ba83370de403386df012e022c144808100ee03ac32386450c0e1ba440988071022202c0cd810b01a203240189325026234a439686ab0e821d0caf685f30971066e1bc8573104203ac2fb86df0dc6019c40386cb101638e4089822904b60f1419a8cbd07f61b243a0872d0c2a0d5469b842d1ab2536c2f585111ac235a43ae816d03361ecc49946158ae6326c614840b1eca32ac2e38511196914560f980732a261b7c40589232b9214541e891a91a4514560ed95131246044407586070192033c4a282e705ca191c32286df0dce1ba4403880b066a0a6c01886150732145230ac0670c2a57b44bbc97706320bfc90c4977a4120c0c93949458c8e19141bf837d2a0200c2491c57303e601cc0ed80eb2a261b7c03394f5022a0444113825b01824e146ea8c9b1852102c2278f65195632d43fbc5c322251a0e11483c08a2b1cb428d851500da58aa30ac7410a9d16f698a93b0879f0c4418b907c876f552caa4407383b60d641ae8073076e2edca488bec876f) (q (ReplayFast.packedGroup 6 0xf3c1aa83d7081a25a47b288b50b8617143a8892327ce21ac28a9613186d248e4f094a9140521ae4038f650b8a170c3a886472c26191c4038f650b8a170c3a885f7102e1b2c4058c23185a30dcac291130eba089c4dc8c34879f28945139613185d088610e838300e633641aa822118f908761c18073079e0874a2785c32b0e174467b8247102e104466c8cef12d206fc45d88b710ca253c49181f08eff201c1be94a2843b091c66f8d09104625a445c88bb116a24044598cf100ce22ac5188a3327ce1b7467385fd0d96087466895851cc21d741b595d519f508765188a3327ce1d0c1be8515043a172467f43cf870601cc03388070ae60f3ca198a3f19ca28f49f383d708163d9467b85c30b8e025c68187090222144425a85b8879f15cc410824703b2019c20885cb0c1e247c4948863129e22f4227896919ba289451393e7079e14542ea84270a1a3334910944d061e56021e7c247104215cc2e5860f125222f44b48cd8870701cc1c1877f28d221ac1c1834700e61dfc57b943515be0f3c1c1886b068e2bd440b834915e6019c039877f132257f457349918b96559404488af06362194a26486b80e60e0c3bf886b088e2f0a435c06715c60d7c5e2877f28d22f244359435172121ae36e8bbf09d6030c2e58e57123e218ca2695fd17751dfe60f834706b62ef21c1c073142a1dfc2238a1500e61dfc4f48991068e0e0ca1a8b0c87072854039877f13d226441a38b8f03b6509c5b98347170e172c2088067103636a44da89b727ce1b745b380e50bfa10c457587090d6a02245a783830a2a2d0c5c0816b037e543c4a7886a81131044ab280892b012bae0338347170e395c48e88ab2aca57f45a7499180e6076c50a877f13d2509c59a844700e6019c6878d07132250d461e49918dba33ac27580c30b96395c48f95fd10c6513466a477f93da26441a383450efe2d6c4a18b548eff019c1a38345133e40ec4d193e716c210c4129857315d62c045aa880700ce267c81d89a327ce1a7c40b86dd16a617f436585ed0f562d643d685c52a06183c48e891f125e253cb06877f2a1e14347b84aeb8ae6094c40b8345068e10442e5860f123a247c455894f2aca113c5a38b590a2a2d524c8d03b13da019c4038aeb13262ca44c88b3727ce103457e8b3112862caa57ec3d70ae620bc7b28afb165617143d58b2e95d70d6c5758cdf12863362575c9ed0d9640ec36e835b19ae339440b85732c16247448f88631d2612340338a25144e4f9c2fe880710162bac617960d199a56143ae875f19b658546604aeb8822030c7429551036e33742df85d519b128560399469294240ea4f6c9ed166a0d6c67149ed868e0d145af49e9888e266ea3485e8932f17dc7e48dba8bd307cc03985e9132e55644cd49b9812e15ecb11499b8dba0d1c21880670d96202c5c489af135a2d8c40b93e70bfa50d4afe8b09251e2d2c11495650f5e566c4568b3f0ebe258a4cbc5e903b601ccaac93bc8bd307cc1a381db00e6019c2f489972bfa1434aac94350ae620842fb84310d96202c4c48b0f13162bfc9f382eb0f5e4a3c114959b15fa1d7c1e8893124262c14aeb857b160d265ea1a955926b517a60f981db00e655642f447f78a22377a2f4c5731042094c1a3806713d257f42f483d1251e08a43fb8b451672172c9ae95648fef202cacd83c12bd64f9c1b589bb133a39842e5935c8bd3019cafe86dd0ae620841a384310d9617a44cb8b75137226ec5b48b51168a4f9c07281bd02d64a3c0869345044e1fdc5c149978ae6208412985f70862172c3078921123a226c4ab88ab2aca265c4cd8b3916921d7ca2b80e5125e1e5c38b8733037127a61a38b8d0b96183c221891d082622acab28b4c8a2b075c28a410d8b8e06fc9a240e79026204417b80b301ce090c086816700ee06724a2c5d52add113e2e58821089e248e18d950e8f9b115cab78aca8707202c1c186838d064a3a0f9d46903e51aae35590ec8ea3115c22a85b9145d1aae18190f683e755640f9469da95230fa110d4a9186508769f38ddf2baa13ec288956129da33e20f9c1db00e6019c40581f307a24a3c114825d043a30ac9ad89e313c2580210ec44307fa4a3c1148227048a019c10e8221198a2c9466588210ae6030cafe88e7037a32fa110c6d907fa204c4038811101657ac1e083c30cfa56ccacd93e708aa264c2e080c3145e4ccc519421d87fa34146868b33104215cc061841311ce06f466941f383b601cc110869d03e60874a1a8c38843b1b74a1a8afb185608743a88c308d3b088403386cb048e1a7436e95fd0d562cc46848ce7198a334440b87af0bfa03742178ef88d57091c2fb88210ae61aac22183fd0f9a2cdc5928b270b961ebc217875f2872183a3e6c5731042091c06187cd037a239c665875119d9239e2e593511d091f3665f8ccf0ea313aca7146ab8ae6208412386ab16222cdcb038b248d570d5c6428c7b18ea31dc2e580dd085e385234ec2471a0a34347c78b33198e20842b985cb02d6183c49094e310b63db2110c22103e617a6a1a85e88443076411085e980ce202cafe850d251e110caf582290782566c1c58e2727ce0ece01580d528c108861238d051a1a2ccc41085730b96030c30784430826247c9b68cd2843b2bec1ab8c2283e750d461d41db80e6076c11094a706ba01cc1a481f319c6) (ReplayFast.packedGroup 6 0xfe636f83b3104217dc36c86db0dba019c40386cb07f20d6c12b8441166e2c945938a1911690fe65948cd7144a33942758649250e37dc2e28cdc839309640ab93c3041a023404181c7039200c413b827d073d0ece513835b13250cc636c86db00ce09f41be838b0c92389c1d9428f8db21b6c36f943100ce201c14783f903a60bdc1fa833104fa0f14513864887071b7c039943113da1434213843f13da336412b83c5104225dc35a8383089f0d6c595443fa862109c36f850d089e0cc412a843f16511246598835b18f1113ea1884270dbe143436e882106620f145948cd7070613ac35a8ef2878b0d6c1e58b2487072ca46728c2f199a030caaf43318db61b7c37682b106620bfc1888317242e453484d828301aa482c0108651055e3cc48e4433192ee49ac9048301216612dc93786090b1e49b20f9c6d90db61b7c033880b068e0d144d18c7916c2267c324959516760cc40f98b0086631d7c41085f70db61b644cf89a30c9210c436f88070d961a7cb068b4705d61ebc4b188ad07d207145ac87ab16a907ce1a383450dba2d4c07288210db6019c36c899f134619245b08431101626445a38b55104215fc28a8b5716b205f62b6816f0219022640582610126523436d86df0126505407482af05c901ce039808902fa0e0caac925e82fb01cc044817d070655645d341db8ada2fe20bec0730dba0e0c03380970222122c24280cf0192124422986db1026202c23b855905ce09dc9f3803106fe4eb41724089870601cc04495e307060f1404481f3068a076caac8331068a05f21e2c1f307065564044834503b635d462a83c5089e35dc6b78d590eaa579c20d8d3705d60ff440385eb0fea025c08880c1096a520c6b485e90b7d113e1a28d6f1ab215cc41082470822172c4c8860f1a6e248448f8901129e113c6b4894509f6142cab08d60879f0dd45cf823107810f16ac38345066355646ac417d94fa29ecb09408980e602240be8331286a4122198c17d29520e0a0bec089070601cc1e283cf011207cc1a2838300ce55645408a7f27ce1cfc033808903e60d141c1955914fe2a049f38c57048e0f3c36c8073100e35e41989587012e35c40888709103626442e580c1143a1ad469c912702fa35aa017c02f005a0e1c9f343cf811207cc1a283832ab2356a1e2d55920910ca615782de8373009c0b24089a94207cc1a28383011206e419483c5150a2a0cb098c58878b0f3c033838303e610c41a18345011206e419483c502c6034412d8e3904150f3e1c181b900ce07cc2188343068a022419485ed078b205c61289eb13de4f9cac38c5304a615cc1e283cf123a183c2e185c518a2444c04b85e9844e53621e7c9ef13d64f9c3a186dd189617f43659585125e31143d6837d0fee31421e2c75d0ebe313c62083792ba90ca60dc83831ca2266a0dcc3832ab206e210ec23307f506e603981f3068a0e0c044923f29523132073c5731aad02261c180e72b0e0e0caac81f3068a02246ae417d86fa502a044c1f3068a019c0398331048e0e0c073944f0b86205c04482690db254740be8a6d03e60d140338a6b27cd05f63bf8d32811355940de8089115e0c6ca2840e780ce01cc0f983450bd20cc436e83831016039c0be8d4d14ee29e484693e7043a35cc0ec81b90a1a0ca469a41b98bfa205c12384310d9614541be8d672baa06fc3d6931b1abd05f61c1806700e607cc1a283310dba0f3c0be8a851506354c9f380e50ae620840ec84310372143469d8329884e0bac90441b98a2a0df46b695d5021a05b46b2417d8ae620842fb8247068a019c40389910b96183c490891d123e253c22783c5037205f49f341b984f609f4539940b14ad05f640383c502fa1c2c4ab889b0d961d7c7e394572a9e575c3cb864f04ea0dac19481b92baa29ba1e7c5731042091c36e81f3068a10c4033880b07a20f3c34e8a851aa6349c9f380e506f2566c3a181671bbe04342888d6c8d3b0d14410806700e60cc41c188071322172c307891f129e113c0be83c588ae115453a85d50b7105f640583cf0db64f9c3a18893078a0de4114823902f2583c0be43cfabd629021e2c80b0e86566c44943318db21b6c1fe840508222a145418d3b051e1922073c3830bd207cc1a2807301ce355a10eca7914ee0f44b088d2081cf091c36c86dd068a019c40386cb101620842b98d4914d629b46ae80e527ce26442e58d330c1e248448e891f043a216c443894f089e0df46aa81d707f60ba450e80e706620444114828b00ee0f14a9d816b1a350876403880b07a2346c1bc959b046208a477841f38706087403981db079e30ec68595db03e652a49b143cf8d3a08740ed8073079e34341238a37146a342c1c18807294e17ac0f98d0519c24d8c410857307ae102c2208f651172171c4808d0129ee1d449a782270466074403f81148ea313ec285956119f91a760ed8073043a33ca1e7c3cf043a076c1c180732b0e33ca1e7c1db00e6087468581f31a0a33842b983d7105d08761c1955929420e0c0398067043a41241e794a918790f3e6878ce3147628e49f3880b079e341cac38cf4879f0f3c417856b2c110f3e51c8a3b0792584466442218452581210ec21d070601cc110943d2b0e30ca110c383043a01cc1e782210d3a50ca1e7c38300e630e4a54908c844308741c1807300ce201c12985730442))) (q (ReplayFast.packedGroup 6 0x1bd4278405380a63ef2623c6fd09e13116094803080a7014c76b8c318bfa17dc7108509118623b41af84f28a1317f42fb8c3080a717f42fc85fb0bee09dc0298c471ca640943288c451c321bf427888eb11da233499d88f5118611840018005001212547e98fe908a601ac05a80310252049c8018f490e321422623c0410bfa17dc08084f311da230ca779024988b17f42fb810309e623b44618e232049310e38c8370987f19bc02c88c11bc24cb4a8a4c3d84ae4fd2286c50d2b62221261cc4370ed62052132c2650c3130deab1831305fa42aa61ac7710acd30ce1f795108e4f06f4a8689108e471c9c39188149863388461584f0985b13e4615c8ef11891c7638e871b1029307e1248411018607c260bc7bf2be1057e0a7815f280930462078ade98133d9c7b18242980f1d9c3b286488d771aec3b2954697f31d742b8879897df09a49474be78ed215f43ce4be582da15c49b84be1904a0954277861297bf1064a954bd98d4e12ba5ebc67b10292f4e3948031280a01a419f4b21993a2c841b38cba97930acc16391e0868309e41a040e38a86038c29e43e78cc20f9c3644b5588aa190431986c909712b965aa835b15c92d565e48b5497a30d6c5c54bc986ba2dc2572cae51ab12f0e3a98d74977f18b431b86c8977b092420880c3224d2eee35286c8977304dc9f94597802a00420a3c2650b2e4d220a0c147000a05025d9d28f04564d4a1a8cc2318520d446124b1185aa0afc8ed42ab866a0aaa32fc65f162126e612789b8887f207c21f4baf8ede566a5d4c76f2b912e861e8945697231dbcaca48778f8221da5c4c7751e892e1e33f904097071074a8d42e38bf20b8a087c5fd021d135622684d4970315b4ab84b7d873e1fbc1d24b778fe61fb41d34b699042183a5b3c6b926fe11625b1c04d168d0c2e1858dae860f0c1c59ecb3d06460c3418f9078967b2cf483f830921392cf61908b3c96c34b0415f91e896b332e4657857117652d165a28dac96a30ae44894b4b9aae31342e38d54855701a41554b4980823d025a3c66305112d167848bfe96872d0c5db856d175d2d0e2b98cb2863b0c748544b3d861e0c8c8a74b398aa604d2597c0ad2b512cb6afb802e96534a4424242c98592406481b4b118cae19448e146598ca6196432f92e0855719e41554b0f8572530a584c2c51ed12c1e15b93a896071c3c39b4b019602416481e82b9208d2c06580918d058a450a580c2b705a247b242cc859092d286e1a28c7a869b286c5808a7d069a289a580c363069628da50dca1b140a0d4450540cd866a033257fc039271501f64b3803b00f904be13e812e8e5701149fd45238e56148a57ec03b1c46525c6f24aeba9720c5486e831329712b9e13b82830061039e0738be2860f43349128307231d204e20583ff188d1fde40987f695bf06fc2e38bc694ff1d5429d481390260f5ca9e430b9b4215bc60041db8616076c5fe4a6fabd606047a2959b180d294e22984828fef1fdc4ed4a3d904215b45d48926947306fc76e4a3580c60a5a518c4eb1a9d289640b8573272928662fd875d285d28562cd848093d3215449e49e18b02185a4e1c8070bc2387a4dcc251048e2c024dad2ef0f124baa4cdc2570c2525164a787da825f04bc0184107820e1842314c8210eba15b431445238266148a491c923267a0f5c1e88b3a92472d7c57a83c91685224e44989231aea0d3c6854923a6124f02449cb8b26122d7a372c80b0dca1b82443c18516ed21ae403880b2825204ea9e83cb13851fde54083c914a51eae88a86fd22211dfe2e59174825f204c408812b025d1d460e98ffa8e7f011c02191288d5b208c220469f825205922bfcdc30d3a15fc60b469d8ae615c46de457f8ada302228ac67708f9124624886fd0dee4192248d0630df6419a227c0ed09c110fe41088231add0fe65e983cb17d50f168d48bde87674cc437e86fb25f90e0e6ee9554866308a47f241f39bba0e120acc2292bf103a632b8e008127204c403881102b101ce05880af048500be049802f00e603a436f81c9a8623bba074c093005e01cca188880812701cc01780950126505caf140cd8d5a0bda049c07304c2025406686db022a03a4044c4850916161c23e402f805e01cc049808906b60d7404c957316e1022603994310126022404c957315c90226039802f2862026404441598cfa0aba049c0730126505c0ac835d068a00bc03980932ae633ca0acc07302b207240f9428fa646587401841f380e6024ca18957319b10726049941682b301cc0178093069250c4044d5731ab100be039938d294200ba041c315244900be36c86db0dbe01cca188067101602244f681f3076600bcaca95eb0c9100be03994310dbe02244f681590dbe50c40f98491005e1b7c0e4402f80ce1b7cb06943107661b6436d86dd10160a3c01783c5144a19242bf8515010500be0ae80670dbe5834a1883b30db21b6c36e880b005e09ec324857f0a2a020c1ad8b3715f62cb42b6882e810720845948cd7198230bc66d8cdd01ba10bc0be402f80ce1b7cb068807005e0cc41fd81d327aa5464046808328c209dc018415980e650c436f808913da07cc24881c902b20e0a0e4c44f19b1056612c815728621b7c1d988210bee1b7436585ed03920ff41fc83c51652335c5128ce5198233340ac875f2b0a06bc48e856b2c15) (q (ReplayFast.packedGroup 6 0x12aea4493a6890711c42b0405380a61b94a1288cf0dca014c2fd85f7090612ac23888d31b3912ae24188cf00a617ec2fb85611b3a1b9402988d28907233c37280530a0217d42fd85f708ae1db42418517156a367428985110dc2137c27284ab0b6e16cc115823f29be150a3b6c457119e1b9428085fb0bee11c42398ab51b3a1efc28886e10c9212a444282330baa16fa28bc5170a162a9c3b648df83a200c2467c5fd0bee17ec6c386e500a64d7c46748d38baa14ea467c5fd0bee35fa3b6c6e109be13942548239186a1922372c0530bfa17e42fd85f70dca1db46db8d8b18de15862b185610472202c272476d91e21db402986e50aca08a430c85610bbe11c4469476d80a617f42fc880b0c2e4d24115876d110a1dc62ef8d7c8edb014c37293490452158c22986170ee21db428085df0bf2234c55088ce8dcb237c37288f18bf217ec4a18d9a91bf014c37288df08e223c446948f38bca185a478c9430dc9237e4a185fd0bf24d24114822b0ace202c2728d7c91a717f42fc8d7c8dcb17dc2fc8ac10bfa362c2fd8db708ae014c2808c6f1b4a1b942728239186a4f2c405876d09be233e24f86488b9b137c270880b047215a224dc4df09c2201ca7541e783ae524a029c8d3093617f42fd85f700a617340f38d871afe365428585d71d9d079e2e6805311a617ec2fb81e7156e2ad46ce946f1b8121ae2ed85b883cf140424d88d303cd1736469849b0a0217e42fd85f703ce36da029c8d30936140402981e78bfa17e42fb857b1afe2a9c6d28aa908e211ec43585170dc1014e469849b03ce140402985fd0bf217ec2fb8ab71b6e361c55a8d9d0b1a36fc39988cf100e1b8428885cd0b8208cc27048cf8bf617dc4698d9d156a17f46c385f91b6e2adc24d81e70a02014c44284df046611cc2e688cf19a214442df86a50c91234e2c088d30925236e210844491a716242c08da30bfa17ec6bd48cf83ce014c23f85cd1f6232bc708447b89be22142a9847b04661efc2e047c390d6137a3dfc7bf0f8619223e9c6dd1109126e24d849d0bf61f4c2fe8cbe8fa7126c24e85810bfa17dc2e7c57b1afd126e24d84928b9b11fc7088fb11ff200ec32d8c88893717e42fb857b0b0236920dcc0190371079e2e6805303ce126c2e78e35188e1bd447b45cf8636079a2e6c05303ce126c7d580530fa6079a27bc2b10511126e3278c4a83cf014c0f3864f1f6e32e480685fb0bee116446088cd11ea31646428fd11ffa154c2498cd10ba2149c6ce44938bf217ec2fb8cc11b35079e0f384f70b9e12d425b850109263eac7cd85fd0bf217dc64a8f150936237c46d891911da173427887cb26e5124e25a8f9b0bfa17e42fb869518a2124a350c05101a9173e25a84b700a6193c28085fd0bf217dc22c8c7d1182232c46388c301ee233447a887b123223b462c8c8509e21bb43508fdf1f823f642e785cd0aa607643e586c9177618fc23f8cc51c0a53dc56b80d500a23aba350cc5700a5079e0f384f70d4238d47cd8c4d11b6233c4768c7b1bfa11fc66646a180a6193c66541e780a6193c2fe85f718a6014c27b84b10bfa17e42fd85f71c6a3eac3508f9708fe37f463d88eb11e223d448c8c850b9e3e8c0f385531cde14ac659849d1af513de02984f7096a234c7d38c571fb913de029864f09ee3e9c721810118f913de029864f197223cc71a84f7121131ee2fe85f718f532562fe85f90bf617dc6c78a1d28ca49346c285811b15234e2fe85f711a623ca63dc0ff09e5315e32785fd0bee315c2fe85f90bee000c24a8c5198a2236a483c90712991a8662c88d109ef23bc2fe85f70dfa040427b449b8bfa17e405686a1093531be2fe85f90bf617dc6db84711b1530c6063904a91ef17f42fb8c6f09e223b446d48f38bf617dc76d45018a0230c447b88f309623e6a479c6631d4a23cc7d848f78a0230c42fe85f71f6e23dc63d88eb192931ee99d8c6f188f12cc7cd48f7986238d418d8fb68a0330c47d88c3100a617f42fd85f70a023e9c3c3857511a724244778c468a0317f42fc85fb0bee234c7d1870f0a02314447b48d39f56335431885fd0bf6234c62c8f970aa6333c66248d38fa63edc25a8e350bf217dc46989190b9e079c63d8e6e99ab3eac3e98fb70cc63a944798f9a999b31647cb48f38bfa17e42fb86fd09e223ac479933b1276124c31187d098f718c472e8f970cda198c7528c59119a24d43e847d38bfa17dc37a84f111e224643e94c31999a30c2625cc7b189533462fe85fb0972333e24e8cbf997e35ea625c5fd0bee312a666c64b199717f42fb8c5398a61162662c5f90bf617dc28e8cc18b1236da65fc5fd0bf617dc2c48d86997317ec2fb878708b24ca42ba45098dfa1422626c5fd0bf23132657c5fd0bf216cc7f1896711824cec6378495203a028c25b8e489863192c61885fd0bee32bc22c4cb38bfa17e42fd85f71afa366c6d28cb188e216042404caf918623b464ac6fb09e130c66188c94993f0ac4a4e4c95a03a198c7654c8988c2511c642c5f90bf61c3c2804c7d8bfa17dc2798c7b985611623e9c5f90bee1f4a63cc0b5006131de05980308fa71f4c2e64c75815e02d44424c6f8bfa17e434b849280a7014c7de4c598bfa17ec772405380a63a1c02285fd0bee40943288c5788c2314e4618c5191da311a627c2cf1cfd313605184949897) (ReplayFast.packedGroup 6 0x116a496c7d70cb6116446088c7265a250417f8737247a18944969522958311fc96d8b4705b647f45608aed87320e5c1c592ff226e498441d811d07564e62560c31725812ad6543804d11f3246416388f8950f4a1437e92929233469c37e91b891f323e437e949d25b523e6a4e92d2817f2e1caac942b036a02fc47c95431232534c8d34919963e0404868949d211123e685d831322ed1f4e2758bf4817f1f4c2b980be8fa72bcc1ab8bb48f9f098ca97940c82d315c40b6816917c91baeaf98147013519cead185148b9f03ac19f45a981da1f4a2c5c6a91b1d14362548be684cb162c132450982ea414a26ac7110a111176a0e814086470ff41888f1086432a1c71142a78dd6501a148d3b50d1d08fe3328288847716642e7423585e603c4286422d8b6e0a4480595a11e3e0c04148900b2b423c7c11682ff1f0508b61538f3d06420a448058e412b423c7c019823b047e08b411a8399072e39a42a18c090756330a190ce811d790a461908f1f052240441918ebd061a0e647c1432386420c2478f432186423e0cacb83231c8110a63f884c086430a4480895971c820c841cc8ebc8523195c225843508720c0c78f95b11fb61a5cacb8e410082117405188c11196231c99d88551282126475689191cf623d434b803304e2376c21482911e7a38947fb870f023e141458185a909aa24ac39a81430eba2f943e786732b5d0a4608b82710e2204744958829052223e248cc03304e20c8475e83911e7a1c44495866f200d16ee2dd8919183927861af8af49063180ca6245bb8b761b1441845bb93c22fb42dd835b15e916ee2dd8ba3154303ac72345bb923216ec60e491993c224622ddcaa1184227845f6840f0b7630642e58db910362ad404b811101822b0460995cb224d2b0611387091dc212dc25a85be956b27845f68355176d2a864f08bed01d60d54a908bb693c32784aac8af493c30d7c4008c1c8e4b1c941c445bb8b762bd41af942b183916ee01789cb0b7630724e5c0eb1a26513c25b870492330d745f645bbabb20d645db41d183a2144c2dd455f8abe11f2484c3c5183923de0258c4491e310bc0b5886c91a7556457688d306ae2eb2469d55915da27344e588f1180223dc5ff88d3251e08bc21986df10622ecc36186bd053a301c324871d0f3d23deaac835f15d923c6aac8aed11be0d7c5ff48df8ef22002469c347178105f6410817c90b3556457688d31806205c42c8bff11be2ff427593a317e1237ea3688df0ba22fea46fd46d0b8650d45cc88172ab22bb4ae58bbc90b35564576943517321adc27784ed17fa2fc46d18859177a2fea469d55915da237c5ff84ef11a5237e46f945d17e1237eaac8aed09d6234ea4f8bfc919f1f04aef48598b8651b2407c4170889200601787068f871d243d247bf8ed61e8a3b8c12118851db640283f68e9712ec5ec84c28e77300465683d31ab51c3619f9362868309ec1a046eba6ce4a42372c76b07811b861bb83bc8bb708ac113859d067e201c1fb45d3a99208222e7c099036116de2db8fb506360c0c7178e328b6f16dcad08eb28b6f16dc7ba95a10e1a3c4c180803305160b7c1538f331f5e00cc21b880f08720e647aa879f1f760eac3c48cc88b6f568478985b71c6650b417e8ea28b6f56841808f128ac31164a088e6c8a2f189c3128dfb0d121cc45b345098cde0eac161868f126a4cb408b8297001a0dc204fc09f1c1a14247628811048208bc38385170ac1169619f90008ac3158426185091d8a4e1431785a50971158640887070a123b1404f8e0d009a09041178b470a2f0b6c19f928f012e40ea04fc5091d8a029401b809f00223fc416b810300f2211c4658e231f591446632807a813f180c302805900b6027a285c8591c41142600884691f5a3fc40238ca08a03206c37544e58e1e141a255c5cb049a540a254c74b0e761922241c4390dce2052151d3e70e0d086e126945e80a70a8c029821b0bfa17ec24185811af5124e1c7936a89070a8c2c480528547014c10d85fd0bf20a8c3b8861700a511de2e98dea85475094029c5f70bfa086c0298d7e83ab075446f40538bf617dc2fe821b1b0e15ec2fc8d8b0a16124c23b8a91151e122c02981d503a200c4025848280a717ec2fb85fd0436361c2fc8d8b0a16014c5488a8f092611d43df82a2893b012463c44938bee086c2fe85fb1b0e173c24044838baa14f223dc39907260fda029c0530cca198423d901d1f6e1424768447b8df6086c02986610bfa17dc3848d9088e752243ef421f8fbe52b4356421b80a611cc10d871f043e11c42e6421f80a6086c24985f90bee12743a18da4843712a4239849300a617dc24184e50a0214cc553821b0dc2127423d421b8bee124c02984a90a0214cc241866126b236b424e80530cc2170c3978801043e086c2fb85dd0bb612f46308db1018210442554501a9ae11ca272c45708aa114c3e14483895211cc24980530bf217dc2418da4895311cc238849308e612a42fc85f71b4a15ec24044a988e61274238849a88e7139424985f70bf6367455a8ab70bf236dc0298473182e127425c86610dc253cc25444738bf217dc2fd8db7093a17e42fb85fb1b6e11cc24d44a98f7e192425485be89cb124c2fd85f71b3a17e42ea8db68927124c2ef8cb10bf217ec6d18d9a890714b429984828927278430b8da30925)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc56092f4830f02549c98c9b030e1c24a168220830f326c4b88709077a198c6a340e788fe4bac025801100d6114c04d940d029606840d28b17006201cc08090e081b30ff41d082770abe012c13580ad08fe1de403584530562026404b82db050a00bc06c85db077a0efc11c93250cf61dbc25640d987fa0e8421e87910f061e2c97a920507561c6497c80d90d3e4c74073825f269103661d59021204a04dc21e852f02c64c0c304875707b606440c387ab06de1884312871708b22304461932d11da0a5c14984f9001a0364195836d12660f84112436f86e20dbc00283df08b62a1c461934b11da2ad408084f88f57225444888c910fe116422d861f00020a5a3abc8a1114e045c464845908b61884002837088ef157c025843d07fa02b423f877900d6114c1ce91b90f5609e433f884b0562026423b91b30e320ea41e88eff0a621d5c3a181530c9241b4018940505e24d02298c8d317c511de2988e4f0d3e4c7423b80e68e331c640908c43112a224447e88a30a0a15c41ed484b8cfe09e423f839d2372012c008806b08a62e1c4da9291066a4dac27180bd0062054c0a581db1096026a3d5c43d05be452415d83ab0e7e2e241df93e527061d0640587068e7f0ff42218c868abf10f41fe826b015a11fc3bc806b07460e7c3978277009a19946a3852d0bb616dc87e83ab0abd176e026843d07fa47f415d83ab0886348c6438709012e00bc18b82ff21c248f4379934a8b6f047402283fd031e050c22f884d0c42195c08b82b506e60eac1ee83df125a480c2c591ce84d711fc035826b25b649e43c592e30b6e465c13b804d073a0e4c1cc8665225649649578d47031e10f48fa852d05760eac2218c8701322f322dbc26b08fe4b6c93c878b25c600442db806b08a609fc18892af071e0e6c18982fd062a434c91592e1009209ec2c580b30cc22df4a9184b5083200c44a3805d249a4d2c04b93f9021204c4153426b88fe09ac93b878724fa176c1c783930e7d176e135847f24ee1e1c93e85db04de09ac924847f24ee1e1c93e927522da0b2c3a0839b221e010c08e8851194221cc312811706e60f7418982fd062a42d4905858b24f51d06135873f8e7e45b22edc26b08fe49dc3c3927d24ea476c33785db22da3284021910f07361cfe18892688bb70e741cc86650bb51bce35482fb0d4f1a6c17a80b7067d0bee5c182fa8bb749a4026827700d6114c18c831705fe0a2493d90b52416025ca91934b0bb65324342c4b7041909ae056847f0ef201ac3c9878925be09ac8ca8277009a0e4c1cc866524ae4aac21e8d4723e60eac296855f88862004691452d88a60ef41df8239264a202c33d871b095b157c32484ad110913de5d7864884d711fc3c9878925be13dc135925689ef1e4c3c492df25a60b54189831105fa0c5486892ab24524b741cd86a91b1e1cfc89483dd10a2328408e88730c4a3caa135c38f06224aaa056c4f7015a09ac96a879324e909ae05684f704d61a1437b87870f264a2c946852d0aee45ca296c779073a0e4c1cc87ab249649ac022811d08be11842b888c1119623d442a958f028a4a0c0f4871f250e14b4ae1426b815a13dc944878b25ea2cfc8d5839d072644c492e818f023a117c31082b507520eac57691f8815b1bf413580ad22f649e42bbc359293902b613586fb0dfa13dc3c580ad232e4b8c97085770df61bf497086610dda0bf402e922a8aef1fbc18892ae815b13dc3c5878304d61bf440f877915ee2cfc8e28b3f0dfa1bb45b391bf0c121984764801108fe114c05686bf0fca1d043aa802f0c2e2054553867b0c9102b659f86fd0dda2d9c330806b015a011487a839b231a1b2435482ff22b913ce7018bd2815b1bf48df86ed0cc21bcc22d88c1118e230c99d890b11da1a9c8d080ad09da2cbc02e915c815b182476384f3098a132c3648bbf0d2a1aa423e915d0a8a02b42bb84990322061c17146a78d4e1b225b3cb3f0fda0f9c5abc52d0a7246cc87a804517b60aa259fc2c729392bde37d8fc32aba5272135c6fb0dfa13dc1359311260a4b841ce8393227649940c7811d08be188415a83a90756480c576c2db252109ae27b877915ee09ac576809716c52bb6331804d051200bc04c82db15d909ae37e92790cc6013413b86ed0ef201ac229857316c6025c16d802f167e42f45ab833b06be1bb41a48b2b207609ac5984b578166548c354858b26960cfc98786c8967f198c37e86ed062e0c04938921707320e5c1c586a9253e1eac92786c912c21fcc94c4af78cc6013427b847f0512198c3bc8099012e0b6c0178aed07ae15cc2b883d106920d7c57b892317122d5a57bc1b51662569c59f4aed8dda0d241af835d15c62ba419d946900b92b060808ab5a1d20e748394a87a48e0e74882492da40a47b41ce892d21f926d65c3929128924daca03492d808a22fc46588550286050408e81e5216123e61c98391227a43a497192cb008a07945e747d7a73e050227bc47f07662a1c55a88f90cc624b427b87d6925b0ecc47c92eb25a626d4342839d07260e64897925b2572047449690d903ca0114a0f492d808a12dc974902908c11f5e23f8a8711f22ad41d987790dfa4b6c56090e1285a12dc04c809705b64bec8fe8aed25822d9c97f87d7125a0ea41e8835f124651a457b4b67a5f64b6c1ce8393226e498402281e92742) (ReplayFast.packedGroup 6 0x17446318da7081e3bf43d688bb117a087c459877d0f0e4ebc4b784c9251100164798db5036a3564411872f0c2e170c2f385d118c6369c20787ad043d000e1358b3f015a11fc3bc80d90f260b543c480e7030e10f40d091bd21e2012c1ca81a50cde451c0018005170e097c192809504dd001600181a108fe03643c981a50cde451c13c86250f1246f407390f1072a459c0258ebb1d7e469c0c3843d07fa0b54056877900d6118c229809704de0c940178eff07524dacadd91b102420dc444888a307b600140189555024a053c402870708860fdc6b08b5d1a6e26e45f280fb07c224140b6886c800b068423f80d90f261e248de80e721e20e548b381a50cde451c3bc80ad05aa061c21e8097000609bc1928eff075218949b595bb236204841b888951192501c017827904d619440358453004e03c42308885008212748444003834211fc06c8793034a19bc8a3866b0c4a188c3c491bd01ce43c41ca9167030e1e3c3c0826b0ca222244458117119200141b883ad0752000c77f400581b209ac328800508c1000e44488f5022e09e423f8ebb1d7e469c035846308a60dcc1f183e107be24c4499915912020ccca478003233e02f447b85052361000e44588c911124cec75d8ec11d7e08b423080030082125c84484cb1ec2091411241a581b21e4c23f8789034246f407390f1072a061c21e82d504d6194405687790d1a24d449e8117115222340d2829307524a4477f8097064a09ba149c47f22ce012c21e83db030a097c04b826f064a3bfc9b595bb0ee246c2137d1a706d2040418c82ff211200bc8dd91590b1602cc02786610d520bea12fc06b170e026c19280f706d1069606c82d5015a09ac328868d1276232449a932d034211fc3c98789237a039c878839522ce451c1d59191052d068606c87930f1211fc0738187087a0ff416a826b0ca202b43bc806b04ee01340d0839d0cca0e4c6a3852d221243ec33783ab0d1a1cfc22189350132025c491932d068e0a4a0d0c0d90f261e2423f80e7030e0b541358651015a44e41c8926306324c043318d47240219bc1d5868d126a4cb414b800d0341061e0c381a522720e5c96241a5873a0e6488f4187a37a462c1cd90f081cf03643c4879304d602b423f80e7030e46f48c5838f22ce047402282d50ca2118446088c3022e20b4346862506e20f4422f41878f121e4c23f818707260e2c962418784d601143c482d50f261944056847f030e498c08e81a52722068498041a588fe23044618117105a1a34312866f06e248041d48aec834311fc93182d50cc6351c900866f07561a3449a932d022e1bbc149836d24820c941ee94b0830f011416a865108fe0e6433292511a8e04748f4866f07561a3449a893b265a045c46486ef05260db49c8921f064a0f74a5892c281cf036416a879304d602b423f806b08a60ff421e818701ce068402482770062097c08c81370ca20e4c22f83d10349097e229806b04ee01340188119008a04dc3c9865108fe0e8c3328d470512025c06a81d908c2230446588c3022e2154416813d0d1a0f44312866f06e24752073c45300d602b413580d90f260b540c381a104ee01340188119026e194423f825f0cca0e4c6a380e703ca4fa4857866f07561a3449a84051cbd039e03580ad04d603643c982d5030e068423f825f072609dc02686651a8e14b421e87890ef20c6418b82ff005e438c07390af214a0eac37984431881097e3c48793062e43920d0c13708fe0e7c7c5827d008a194423f806b08a60124018811902660ddc8d884611182232c46188f510aa20b40a2868d03d2189433791b70a0a451c2a28eff280e12cc926418784d6011409b80d90f120b543c98651015a11fc23088c3105a0c5c346866f01ce02cc0c382ff22b1061e0c3839305fe49020c3c3a30cca351c17f91cc81cf4394844826f21290366135847f00d6114c06c827d01ce46e4026839307160e4497f92c1226e196c21e81a107a20694018847f062e061a0eec1dd023605120d2c13306ee14fc2218d1a8343011422f845d023207940188187a1c202cc17f923c81cf03643c580e707220e548e240e78f16036407390f5072644f2073c0d90f16061c13e826b015a1de40c780e7009a0e4c96588f9008a01ac22988bf119621540a18119006202cc17f924681cf063c0c383a7231a039c390843d237e2d5c29895c3281a1c246ac4187871e0e2c8e240d984d611fc035845301b249848b4878b04ee0134933839d0732443492a8045117e063c46588550282050c0f28119216200c405982ff240d039e0f487d7117d0366135847f01b2039c19581a1056a061c87a8045023a063c9f141878656097c16d81a50756061a195c65b0f161c4489b8045023a503c23083d127bd06860d082b5a3724bfc1cc92c08343039c0d0825f034a0ea41d59291030d097e89183992279069608e818f08be188415a4187a3da0e640c341a1a1ea04740c7845f0c420ad41d483ab25224522073c0e70f1606841ce839b231906868e283972595039e8dc83972581036600880ad08fe01ac22983fd087a157c0258477074209dc06c80e70576061c33f8b87136a4a44155936b280e138ca7c80bd00625554092876c830f47f43c5920481cf0e8413b847f1dea012c09b80110ef201ac22981870136039ca06814b034206943c58b170062)) (q (ReplayFast.packedGroup 6 0xecc13780b9030e0cac8dd831321c6032c81f432b8ca2039c23f83150636451c8448f31064e032c8ac426f84de061c05c86f70ca2039c13f80e701f509be229806b04ee013401880b9030e1944073847f04de47ec976866f06560dcc347893512764cb44648371016648ec1938f2c86e71e4c634432b817209bc8fd866f08fe4bb40c3865101ce1a3449d88c906e20cac3c9928a86e3194475b90dc865709bc8fd845300d609dc02680310e1211fc059900924760bfc19392bd1a160ad61cc87a484df02e411fc1870ca2039c23f86fd047e47fc137827f9bf61a4a137c79323c508fe05c86fd030e039c195418780d6114c11f826f245a09ec06590d50626061c8cc426f847e09bc17e919884df08fc8fb832701724b5c37e80e704de0c0486a426f88a601ac13b804d006211fc96e87092012320404c8bc524f6063c3c9912d04de342a11fc0b90e12039c23f806b08a61bdc18a831b06060c6411f94b5213e486c13b804d073200c43d2922f201232ec04b9426847f01ac229827b019642040c3c04d202e00c2065c27b00d6114c0248c76817302e413f8e8b017201ac2298049030e00c413d80ca830f02cc065c31505fa491205cc06b08a6061c13b804d019602e4a02833f26861b8c33b85150a1a00ba05cc45300d609dc0268031047e11fc05c870915f20ad41b7c0972bc50ad61d9870906be3e3c81d8099036a2b8c6348b31031e15cc8998b3504df0e743d240cb819602e211fc0bd016612f2065c0e706ba032c04b95591925032e1af8349009a09dc03584531656501419f93430ce600ba05cc45300d609dc02680310e12039c23f823f01960ad405c8cab16e22b9404c8347036a33cc5a29437280a568c19f40b986de11fc15a845300d609dc0268031017204048738303202e429a05cc45300d609dc02680310e12039c23f8b1f01322bcc13780b929fe2e140da903a86df4bcc18d90da8173118c05c856f16ca11c45bc42b5a5fa0c6c87040b9897a130c05c84a50bd6123405e85c30bda2dfc5c6833926b62ccc9d788e509b9032e38480c10166402405a80af1f1e40ec04c81b5056a0dbc5b88af3170a094c06584b90baa17ac9ad85c316fe2e340df87ad0822206c23993330e5e1e945c5436f868e341467984eb04de221467442b5a5e60c0c91c426fab5a00ba11fc453009a09dcab6809700d600c4384828900ce0cfc9b182672c41061e8e1806b08a60c0c745915d009202cc13d803081cf061c073826f030e45241b88315047d09be0c3826e847f08fc15f82cb229508fe8e182b32405061e1b8823f030e08fc23f8373056a0ddc1d48377057648148fe836f23da0e4c2db91d687530c6493843778732481415d929e856b0dc411f8373056a00141bb82bb08b2231c4a0873506321c448f6838b23ad0dde22c88c712821cd418c871124e20e2c92742b5830e195c1b94187a4060aec0c3423f86e20afc11f864d0ca247da11fc371057e0ea415a82d508fe0ddc8f2804d056208fa1d4c6fd0dee47ea1bbc72f057e0ea43c38377063247fa1d4c2bf05aa478c15f83a90632479a1d4c4590a2e506215ac2bf05aa0dc41cc8397000a2c448ee90f9056a47948f193110a2e1caa1bbc2bf23e21e1c5b0437386e60aec15f927886e72c448fa437185622d8c06cc26f01ce03648a4436fa1fa0e7490240e78576039a17dc33f26a6019caf6426f85aa039a135c6a90d4d077632d940e83932fac2b98d6e83430afc845410588a611d4a6d8648817f08ac19f40058006001404c809501f607243848b6301ce1af44bc80be81f702b40018005011e025404c847f0ef2114c46f8b1f005e3bbc7c781b5281a03ec65b8413083e53e42378ca3018613ac85c40bf8cfe02fa07dc7291c0654649918157270102fe284821e800b000c13580ad08fe001446f80bf0116025c07d81050ae600fc144826e820b32dc1aa95591add03ee5da83552ab22faa05fc779005e237c002800304d602b423f806b017e0134692809b05620ddc2bf836d08e20684029810501f604040ee836f21790776328878d08b2230446588c3022e215441682fb0d1a0e741cc83930c4a19bc33590f923b23b8c8e98045023a07741b9837102860f8c91341a184fe4a240d086510f0e19bc946868d073a24ec88888c928410dde158929323be0cae328866f1d5102fe001826b08fe02fc195949d22ed0cae05f826b000602b400288df06561de4017857f08e252741b6810120fa0dbe1b785730fa50dbe1ad83471ade341470194352a310db6a118b84817f237c00180ad08fe01ac15880e701363bbc02480be86574a2444b917284df4a4c44b917682f7114c23a817b04dd0bee346866f23be1e1c8f242b58cb6194494f42978e220dca149c6511e6109be2b2851b0c91097ea158b86845b1514282421f88a609e433f84f72521039e06c9141057e45ea06cc2cb179100163bc88010c0e000c13580ad08fe01ac00292852526194406c80e7217503669498651250a181c02480d90ca203dc04d82b1293a45dc69291df068e3cc20d2c33f207506868b98d2523b9001605680030009061e94e82bf23c503c68bd878722fd001623f89430009039e08080d9985a1162002c1b51ab22ffc2b8825111e6367c6da84711b02001406c85c30c3209a457240d981b24a643c3929a81b317f4411842b0bce) (q (ReplayFast.packedGroup 6 0x414039869f0372049c09180052aaa087c9b386e510161c1c39d8371007d04160a5809725222e1c0458279000611fc035845303920db40179463020a02f49d984b511ee3b543de8e3907ee1fbc3f9853a820b025c5c3847f252207241b6802f00060524035867f111e09e408284e28393052c0018097170e0524948808b00d619fc4478f0704f211fc19587a5005e518c38386c90c62072492684e3054e4dac2ae8775102a545c1d941c988fe01ac22980bd096223dc29d414b8006025c5c381492522022c035867f111e3c1c13c847f0392052c19587a50a7e150c01794630e46175425884e326d61dd440a83b387e21f220a5c14908a60db401783b3102a1dbc3ba864909c619840a543b38fca1f9c2a1436d8ed61d1a0e4c097252211fc3df806b08fe000c045809716c607245c392910cfe223c13c8453005e518c1b680310d36073ca5e43718afe0d6411f436da5222e1c33f82ed017a02eca7c84e3054e4dac29187bb16ee16fa0e4d291170e09e4229832b0f4a00bca3181c926d64d9c099803105da109c1d3432b970e052407592910cfe09e422986610c921b243b7871f28960e1415380bd0b510726a31867f111e114ca0384e329f202f476a83a482a316cc2f9414b8962150a0a4c6a30d52518a082c6c7020902b61aa835d196d01ce0188c3102c900b665b9577163d006e1a49363036a31fa001c709015a006c0398097000600144494003865601cc16f809905620a64001815118d1000e039832b05be0a6404c801b015a1c24001832b076e0524016802700e6026419582df0532052c04b801b015a1c2423f84b306e654646f581c8829300b4013807301320cac16f82990296025c00d8709097a12e4a8c85ed0bce50da016c0730122006c016806b08a600c4a02802f07c101ce00d80ad06561c240a48073000a0f7a0a4c32b0292006c384818682a3006c056832b0e1203ec05c89088297006c056832b0e1211fc1d9836d0007000c48441499f8652740a8401b8036025c056870906ed02e67e1857702a101ce7e182c718d1006e00d847f04fe1e941458597275630e4948401b805a0cac23f806b08a602e416f801b004e1bac039814b264609640a481ae82970cac16f847f04fe02b4384870d065602b416f80b9003601ac04d870906e101ce05c801b06560b7c056870900d601cc11582390296026c1b8c0eb26c5052e05c847f029501ce039802d84f200b405c407380e60f8c238867f06e111c623f827f00e602b4239437188fe09fc3d28453170e4d04358837087c711fc13f807307c602b4384806b08a62214238847d0ed211cc948955501163bba239c7090e1911c6384867f0e190f8e2298019004e02e433f8b8719160f867019017268101ce607807284ff202c3d1407388fe1e9419582df0516165c33f8f07015a026404b826d174a4eac229827f00e602c43d184a710161dac3b484e31dfd09fe195809705621de408383e1293a3f0c13f95191d150f861f08313062a546486a43e1a3320c6ca8c908086e31cf43a68648820f196432f91990c9a465a058c7390e8a1922039c027020e02d403980b1097217cc2e0855d2045041e26184bd094a17ca056c32b08fe01ac05682df0cfe223c08387a5251e08ac3df87a31dfe202c3b4876509c64d043a693d682a30f8c37e932a820f02b45d2809101320ac4aac847f036a0cac384806b08a601dc017946901f6041c7e1837106920d7c1f08b351c0600c4a8c815116e5041e5c58c1d1b9a509c6e8824f103611c420f841318e253e406185cb1b2e549406e810688e3509c5c5802f088a4c741158c712682030c208934b219a0c5483f43e3a5aa1bec97043e1862a0c4c78743ada3721e248de436da52a0c548bb41819c065462056d55908fe01ac22980ad0172006c013802d0136098c991814b829606ba056c47f25221efc948955908fe06d4195870900d606043ba928f04c6026c02480ad07c1060603592912ab211fc0c080190f9e026a0c0d2912ab211fc0da832b0e120db40478049015a0eb40c083e18afe4c621d6c47f065655641b68049197a4a441e083751e5102b6025808f065611fc7e183b318d244cc163818f015a2eda1b6c06b0cfe223c9488b8704f2114c04d8031264a098c9aa81ae86570cacaac836d0656025c3848005075a32ec1efc3551ae90eb6384832b06da025c23f87a5181e19946a380e719550db6195955908fe0db41d687a518d20ecc1958097012a0f7c0c79133072e3a2421e835919390f7e5f68363176d0db6634847f07660cac04b80950cca0e748998399031e3a249c98d47087a039c5d541c986da0d6c0e443ad876631a43c993050f161bec97a43a996420ea41b2836316bd0ea65c583611ae90cae19580050e120dcc1bbcc0f15c90dce5e1875317a10cae002847f0656026416d80b9004e0dcc1cb844286e7110c3848399083e104c3d29519005e12f49d9833b284e0dc61d9913318d2063c4f0432b809a01aca18809a84df143c29f423f96862d620c3c005197502e607380b9030e1944137832b0dfa08fc18a831b08b2230c41683030d1a19bc83b80cb227d08fe05c823f06570cac13780b9030e1944073837323f619bc1b8868d1e4a31a21b8c93b11920dc4065917886e7194407386f7062a4514337868d12762324181915701963adc843432b88fe) (ReplayFast.packedGroup 6 0x11dc22b845514b2079c53a81bf07c22a0440b84750036289c21885910bf225bc2648a79099621b42b18a7102da271c53685df04c9158e0b3845308ae3a3c2b18a4302d6271a23bc45508ae1ebc23b44c98b220f84540881708ea006c513843108aa115c2fb824d0b961324307891d124a24ccac284768b23006c513845308aa1b2c36b84df14d113262b6857314e2129c4e343e189960f8453c881b14da132453a85910c1715ac2e8c453090116462568a710036289c218810d02da05bc4e38a430b221efa265c01b144e114c22a80db01ca268c2278a68899329b42568a7107c229e42e5881b0036289c218845308aa115c0f385d514b216e4a7e81bd100e089c118823309ce29a4072874f1ce614ec4e3856b27110f86af984ca828f114c22a83e08037174400d84c92ab22a140a3860b285629f42398a690c6619042298455084e1b2435b8219a5664adc26392bc828f182c2e8801b09925564542942b14fa20642398a690d9a17f44f786330c82115422b81e714ea06fc3d685c90d921adca87896b12ca219425e80c11556449c53c8219048e24bc4e38475028e2a02305c01b09921744aac8a85082227ba27bc6b509ed182636f89ca8a37143c28d8a008ba3006ca9685d10036179e22986c52a7e176e04b84848ba311542dbca6d0b0717ac25c44c99542006a1c6c45501a217c4260401b803613242c1942b071a50d41af89fc8b6750d44f245838b6616da0bbc45308ae17dc2fd85fd15222724545858302ed158e22984570b06158a2e0c6c9097916dea1581d90056007c06a86330c821b2422a84bc8b6751a400d457d88a6115c0b5816d0aef29342afce8f156d0e361c6855f285626ca2b2c31b0fc1157ea1a898b049a11cc4d385c3104a13a4308891f129e157c4ce856507fa110a2b2c45708aa079c4d595270ac9157e41285c3080a157c2b2c9bb0bd626a22afc6b72b0115764c581cd1355132600d9435099114c62988ad3104a2b62298c81f10422b3a256c57d095914b622b81630a79146e28d8ad48a47279474789f48a37171c565451788aa115c767450f8a1e17242e58ac28a1f27e42e289f68a1b27cc2e58aa882ef05dc2b144dd8b0a12b63b495b888eb114c22b875f0eba290c7478a70803712b44d1847314d211542658a7909d6137425c825508ae1ad43628a85103611d448f894f003627bc0e68a750b8a1eb43ed872f14da14260b185408037172c00d44759cae55a423a44dd88e629a44d184ad099629e427585c309ba1ad43628a850036138e27189ee8037095440d8611123e218c22a84570822307c5de801b036e29d43d385c089ef030425e44dd89ba138e2f68a6c89bb00ac00f845501aa12f2265c4cb0bbe29b2265d43d099300ac00f845501aa12ea256d62514f9129e229845702ee161c2b144a58812560224ec45508ae1eec43544738dd211ca23bca590f5a079c53a447594ea07344f7447388a6115407a84e688e308c4114820c886710cc1b0834b132510ce4c7834f14090fc6068821087c7114c22a86dd09cd0c16182915b23810c16182831f24850f8636e84de839b0734a7e43df93460d1c51343b986b60d144c943b386da27ca1d4c45308aa1b2c36684e715110db6159931d14da0d6c1b6426f88a6115406d80dd04dd0e565cf87bd072a1fe21bcc45308ae05ac0b682aa86db03444d4432b86ea1b92159c45509750aae5238e8f153909be544933f1455097e3b58682838f071c0a7820c843f097420f820c8393094c512889f174106d62f58540834319840634187985613d20a6d18d057e450a00dc5cb049a510a002c00505660682002d097059641da001c01b08fe000c13f87068007000c00d847f0f85000e002814d030e3bbc00180eb05f5061e9b1814d80360014001847f086655640918f8f177e0bec03787690f3a039c33086c8824708bc94740e78d461a9440a401b9002006c00280e7030d04160e49362811f15cc0b583d12a75006e002808f0246023c04a86ed000a039c001847f16c61ed41a4801b190615cc48c82fd0626041437e90d92a4648da082d0e12a4648f2047c6ed1f1e087c0028003011e00bc19f833b0456203c135408f8dda2c8c002806b020a097c002816108fe087c0da86ed01ce000c035807708a600bc17d833b0e5203bc35486c90cc20aac04794ff1636053413742ab86be2c645898b1d0c162b8205fc0bf0889097e00281610dda000c0358bbf08f9087e00286ed28aa07267778123805e173a082c1611712145423e833f0cf6539a039c33329661a6a002c105252209e40358453000a023c09183b92aa900160e4810525222e1c039867f000611fc2298d2527c2087ca15800504be1a6c4da838f0f4a2c8a12fc279074e11141cf866104560de4063421f84be087a153d4f9280d087e0398eee839301cc948837502464f8469289b5073e0aac209814b8e0e3bba091c105252201cc13c806b08a6023ca1893ff000a55543a083a8820b01ac33f9291170e01cc13c800308fe114c00c80ef01362e4406380050cc21e94a18942b0751031e83686490d524d02039c45300d609e4783867f111e022c04b9291170e03ac063955900e5031ea64825b0486044c063932480e7025c5c380eb000611fc03982690c3212dc08940738006025c5c3814901d64a44045809500d609e423f84530296)))) (q (q (ReplayFast.packedGroup 6 0x206c2fb8457026e00dc2a085c30c1e24744948257023605144268117038207ac0e2852305671d7c5d082970f2d0706224845508ae079c2ec89e712fa27940e095312a9d095e48785c3006e182c22a8457288a07ac0f385d913ce0fc44f295850f322e84478954f065e19ac08e8055058a0a540a28853110507ae03b8a530af62aca070c1eb0c22115422b80e1037e06f456581e714cd038630589dd04a62b7441081eb0b86183c49089571202216c48e812104ae04dc09c813b27b615ec4ee83e115ba208412989850bee182c2248abf17ca0acc51f847300362a6c21583d708ce20dca9d8bf901ba038416b9346856710c441b80db01ca1a9212bc60b04a620842e1860f123e218c490885b07c206640cb8bc707a201dc1fe8a5514a614d41d18375080a299a0f5c9dd15ba048422b8541026e058c5008257123e218c0f582b287c3114c22b816d02d611da0f5ca0107c2094c06081eb03d90f860db81bf29fa2b2a0f5c0c11402181c2e3851b0f9a53f453381b7080a07aa12bc82104a617dc305845308aa115c6dd921d15961f34a7e85b914ce126c0db8231100a1e9c2168a9b097212ec2b4960b09d2162c55f89bb15b605b43ae9459095628fa090c60b08aa1cbc09089dd15ba208412b85ed07c212ec0688b551376051cb058a9a87c324844ab83e104cb0f5c375425782422b744ee872f14021b7441082530bee182c229845704ae006c10a8a3f086211044ad83e107a229547478abf02da099448e85b7021a036caac89ba8b6f10c456594fd2ab206dc4dd80db106d099690e826516a9110641082530c16114c22a8457124a36ec56594fd0b72126c0db8231100a2a6c735856902da2afa1f0c8210c16114c22b83e084af2084129860b08a6115c1eb825707c31e5c493875f08ed095e305895b12ba249445e8dbb08821f342008a66824304841f086dd04ad148e2bd8a488a3f114c22b8a211d1e28b21f8c45308ae1d743af8522860b0ff422242578e5e00ac320851f04ae0c1400d821507320e4c17b83f10d4e57ec1f9451f9036181c2fb860b08a6115422b85cb0a1e26f44ff81e729fa16e412989e7036e08c411988050f4e201c21684e70ad227c44fa816d0eba12ac4f1801b12d20f5c68b44ab8dae38f2182c81b0c1600ac320845508ae095c00d821505ee0fc420883050d4e26f435a81e704a627dc30787ad0dbd0fc622a845709561e9c3d787ad0f5216e452f8ac913ee274420987e302724ab495a92bf0a3e141a12bc60b08aa115c12b840d27fa540c48f89290f4e1eb44a788bd0b7216dc4e843e182421cbc2f681371036182c22a81cd07e2171456489d104a60f84206896907ae22e445b8957129e12e43cb86b50ffe1f721f0c1cd0b8a006c10a8a2f083e0844068834707c10fc609b881b0c161b949fe860f042a0954129841f07e2261a372c1cd1036247c494894f117a1b9412985b70dd750d410a45b7881a25a42db8ac88dcb07344e887ad0fbe101c20689c5042a072c10f41218dba04840b186e5039a206c397802b0c821bac2e28ac913a2094c37783d700360854517841f043e072c52f82eb05ee43fa377c60b08a6115c773961b15663a3c52546eb80561904890841907320be487982fd22051b960e6881b0e5e182c0158641080e103400d821505ee087c0e58a5f138a1eb42e282532206183c18686df928a247a36ec5330ba10486397860708ae174429b86dd07fa0e3c36f851b226a442c09084ab0f5a3c2c7a144ab8c1612aca81825313791b7e40d860b08a6115422b94fd0b7208c440287a70ad20f0425589f513ca26f44ff816d0eba0f441298bdc8dbb206c303845308aa115c36e911b2232399c88e91210b96143c4de94fd0b72094c0db8231046620143d388070ad2139c4fa810f13e11b7640d872f0c0e182c36e851b082226f44fb82530f5a183c48f894f06321f6a36ec45508ae079ca7e82270dbe100c36e46df93ce103c36ec44504291a9e208840713cd1a964dd83df15351a7e0ae853c8d07209c40e8ad48cf727e44ba8a608ceb0264529467381da139a32fc42b0862006c51946598d9a1b3c310ca9108e628ca30cc36706a6006c10a94311381185e1b383530bcd18462f685eb1401179e00d8a2c8b8311cc51545b78f5a20743ef45af831e117a2c8c76b077d160e99684ac8ac7006c515455d807a567a217c1cb07e50f6e217842b07b5152640d810c89c7206c47344cb88e628ea264c59f1dbd12b633a8a3488ef29547478abe88eb17c425c43e18b86172c2e2855c84cb051caac9469137613ac54d421584ca085454284550bce16da1efc45308aa113a132c01b07bd091636284550b05085600d83df042a1ad422a84bd048a03444f7421584ca29e440d824513de11dc00d8a27086216441f084c9039a29d42e28a6d099611d454084ad14e2138c3ed896b124a22cc308860d042a15242d744e394da132412289ef08ae1cbc28444cb903617dc22b8933125e24944b2860d0fb615ac397853a8993091427143e187c229f41328a79048a27bc00d8a27028e29a427589a329520d0c50543e18c66190437687cb08aa09144f7962501a21702132c245287a27ba122c4770036289c21883e1150211d440b8591099229e4122826512c622b4ab242658bf217f453a8da314d109161328245099229e4a1f8a6c84cb) (ReplayFast.packedGroup 6 0x5b47f98a3d0c5204e4272864f11ea252c581411b97ca558407083e1000e26041a689f702da1d742fd87cb0446043c561882102364874490892510b6048454684d701ba24cc4d58715081e065c5c08137027204ea090c47307be0c14517411b81ae114c22a84cf09c22a32087c75508ae03e62f085890a75001e070875502da0d343ae85fb0c16114c22a80f9000e043c10f82650856208c1eb8e31033a05a41fe885710b6226408d85e113861fe43d387bd1262048441b80d709ae139c52d840113e104860df8440823727e432f89af037e048441b410f800e03e4070840f021e05b43ae85fb0f96182c4118251033a3f840b4927f10ae216c42e864f0cda23fcab084fd1606252c4a68941105a0fc4336842b08761124ae282b1023617441ca892b0f6224c4368858915210fc6411842b0eba17ec22486f1126617443d8862b072b16244c1400781f21d742fd80e10f96182c224839510ae217447f895b2ac22f9427e805b08ce03dc207810f0856208c3cb879905ae193c33683f10e6e252c4a8894d108a20b403c95c5000e1b3449587b11265119e47f956109fa2f94305807714a61d743e5826510460f5c3cb879905ae193c39b894d105a57141b38589135d0e56070816d04ca1d54305845707ae372c0dac1370369043e1ca80e081f303840b6834d08a603e41ef810f032e1212207c3d7072b54b410a41978c1601dc04b953b2a5a25ca087c253104205b42fd860b10ae216c47f89212ac22f945b4921d1b76168c20789f1099e21a207cc34d01c2094c410875502da17ec305845308aa11dc09b84cb243a23747f98921123a119c1eb885b1202243c0df85c7260e4fbc00d8215032e2f941fe844500ee089c1158a530a6a1fe41ca87a7100e257c27384cd021a043c07c89a6899b10b42188a228997132c4c584ef048a27f2265c253104205b43058dbb1242216c0ccc19909370f5c13244778eaa115c0da44679242226c48e898b081e110441b80dd01b627c423989e2888306dc0e289e7173e52f41b58ba113c9103e21584310036278a132d469042904ee02f825302da1d742248265147a18a409d864f07e2409c39b43f18c9e37b44a943e18bae145a1a6c0e1065f17bc22b87550a11099630584571042094c5ee81990e5e216c2a089210b862da210fc247049e262a0b9c14715b1046e22984731c9a0d32070c5d10b1e03840b9811b13f2087c56185d90399087e070811b13aa2b4c0b989f904ca17e4159816315aa205c2be865f0c16115422b85ed0a5a150439784bb043e03444d78121049e15ec55b879712b6240c11285a32ac1087e3d685f9102e15f432f8455097612e406886b5135e1f6c090824f20be25b44368215036e087a159c45308ae1d743af857683d726dc54c80db099507962fd85f9156505ce070817302362b520b9c0e10236275456981e5135e07ac51983df1522039436b817283d707944d78817048e15f4305845308aa115c239801b1522103c1eb81c10bfa38c445d88b5116e01dc43288ab129e07ac567865905662b0c0f385d50b722984a7e88052b0a08c42b4875d156d0ace2e486b72a1d07ae00d840f03b2115422b945905d2044448880c114c2079c28d945b158507962be860b08a604840b98659159e051c54886d71466072600d840f07ae533c71841c187ae3bf20b9c817048e15f432f845308aa115c0b98ac30baa53f42dc81b7046220143d3856914322ada0b9c817048e15f432f845308ae17e43d681bf044a489c4998a4d0eba157a090c0dd01b6188208dc5890ba103860b980e1023604840e081e50036085430585cb10360934307891d115607ac5648a2f056604dc0e4956514bd0c1606d89aa8393104c1828a4b03920dac1d1430588260dd41d142b38c16172c40d824d0c1e247c43181ef14be095e209844283df10249f841eb8c16172c40d824d0c1e247c43184570baa1504a7e8137036e089c18281ee83cb182c2e5881b049a183c48f886308aa115c41783d71592079c2ea8a65177215020e0c1bf0f5a182c2e5881b049a183c48f894f08221594473419f88a6115c5228e8f151505ce30580e10236172c40d824d0c1e247c4318121038227443d681bf02e6261c0cf8c1115be08541fe9392833f1044305881b049a067c47341c188aa115c0f385d5138a150420481bd026e07ba0cfc0c10c16172c40d824d0c1e247c4a7845503ca55f43f041738b96182c40d824d0c1e247c43181bf183d046e0908457023607ac4de411b8242115c08d81eb13fd046e12980e11036048430385f70c16114c22a84570236215c42d88ff1242487430785c30a82058c1f8850f03ce53f42dc849b13ce08c440289f12b0a15a42668be513e9046e070812108a6115c08d8e8f02e607ac305845313ea05b4a67953a82e70f5c00d8215286a05ccaac898a82e70d1c4f1411b82360f442d987f68237094c40d860b08ae05cc2a085c30c1e24844ab811b011e17b44f241738c1604dc0b1819902d6279208dc253103617dc305844908ae226c08d81c104ae05ac3af8ba1033e553c0cc879704ea047432782c50cde016409b803726d2150442685c3265a045c495860f02e60acc48e86d32b09095e22b89e503d7058c2f6854083831c4c39887968237226c480860b00ee294c1299561023606640b585228237182c03b8a5304a6)) (q (ReplayFast.packedGroup 6 0x273207cc4a7153903860708053803e043c003845508ae03e452e8ab103ce205c55185f90f5a046c0298a89028e04ec5544053800e2ac422b8455003e29740f38aa30bf204ec22a805302ee4b440bb80530c16043c0038ab108ae115400f8a5d03ce2a8c55485c5027224743d685f9102e03e408d892f0daa1b444bf8449032e001c02986450c661d6422a92e682ef001c554860b021e014c558845708aa007c52e81e71546171409c85f9102e24743d680f9023624bc36a86d10c8a18cc3ac845309a205dc972810f000e25fc22481978e661cc41e3417788a64b3a0b4c7330e623e7a08dc42b0862158a029c01f021e001c305845508ae014c07c8a5d1562079c40b8aa30f5a05a455481771512046c4f985f309760304208955082ef11cc0a384311455046e22b845503ce2a8c2e2860b09d626a406884bd0d6a046c10a8415272505a60038ab100a604eea1e89f3000e115c22a801f14ba079c55181bf0b921eb4087881701f2182c2298169139a0de4123813b151205dc0e48a2a82ef10c4255413b848e0de4229845508e6138451580d7086204ea09cc8210c19007e00f943d0271007e00f81398272001c4f9401f800e2aa40bb81cd003e04e408780070c160ecc55185c50332291c0cb841f042905de2e1810f003e205c3d7842d000e182c2ee819902ee03e45548a470bee065c0a3801b042a2a2451586d712662494307860d04a6129c42c419788060f2c7b2417783320794087801f102e1ebc21680070c1603e45548aa3153a291c0a381c51512065c45d89330dae28ac00d840302ed0666087801f102e1ebc21680070c16114c22b8e8f03ca03e45548aa3153a07140a38a89032e22bc45d89330dae28ac00d8403122a0f541f48a0f05d253a20cbc925120622cc307860d28e6085c2638550828f182c23983df028e28ac4d48aad17c21b3ca1c41778796245200fc01f02ed04e600f813902ef001c55841698b2a174209cc1d9000e04e42e1850d0b922a8ca7e82270c3504e60038139049a092c1248aa9042a2fbc4d44139827205a40bb8007151203e40878817032e28ac00d81990d9a067c0038aad0036043c40b860b1252183c554860906b626a20cfc409037a219c45881f1060224420ccc409102e1ebc0de842d12de579443388bd11621ccc0f881ef1dfa1574730419788121ebc0de842d08aa1b5c4b7896310ce253c0f884f7094905a6003847307be051c51589a906a62ab209dc60b08a6115422b93451552368c2e684df03ca1b2ca17413981f2043c40b87af07ba10b4003802b0c820be409c8a2b08e6006c54481c106b617f445a89a9125e03ac1d49459155904e61bc8247037a559445788651cd6307c54483df1351007e24e801e81f3043c003845308ae066200fc01f01c311542f280e10975007e0878139003e2b0c410860b08aa1b1407c89ab097a0e3425c80c113ee170c0de8405043503e61ad801b068e28ba00fc139021e03e415986c50f6617e41ee842d08aa12e425e85c30be2030400f88230cf604ec430401f88aa1b1425c85f1097a00ac00f82152a5a035207cc6c5021e001c305845502d227cc07c85c7123e218c25e80c1289905a6362845508e904eea3e892e8273001c55680071546001c5548531000e04e409d83df02d21b3454441698a6204e409d810f000e114c22b816909d2065c0ccc75d0ebe0aaa0cbc7b30bf210b4305892f132e24744f9899b0be20db4211821482e7114c2ed416987be001c544413b800e26a209cc1c50f6617e4216810f000e182c5f0891d02721d7409d41398272043a09dc92f0d9a1b3c2e08a88827317e430b860b17c224a448e825508a6115c09c8169125e1d6c2b4816710da036c06e813a82d31b34367813b833e11cc28f41398c162f8448e875f125e1b34367813906ce006a09cc45308aa115c2e68a288237206c20693fd2882543a087c007155d0386015801f28f6529c06a4007800e038400d8a3b02d20d1c4db40e18276001c070811b021e2b4a08dc169000e046c0f58a99136e04e427781728237001c0b489b701ba046c56984eb027310ac21d80070272276c07083e11592182c2298457104e3f3c3fb8e8f065e2af451c89fe82d304e4003860b03322b4c0cb81691476006c21d81ed1f9e06d44b941ed800e05a451d813b003506d600381691476006c21d813901c21fdc14c8b2d0b9d0666a5380e082d305a41a28214832f001c070845308aa113c54c84e9048a2b620b4d52d01c104ee00380e108160cbc4ff4007800e03842bd85eb08ae29fc0704007800e04ec55d835d0692179a09dc24501c1001e00381398b1e038422b85eb0d3d048622984550ce5001e07083e1069a001c4e889bd0eaa06fc08d89d51042171c090813901c2115422b85eb0a8204dca9493068273114c22a844f1392091427489d88243182c1f089d1137a03e448f8863049a171c0df875508ae261c06181b503d9046e08780e081f320846dd4007869a03841f0860b08ae05b43aa800713ee091c07c8857123a046c2a081370331046e1f0860b0b8617845b48ac281f303841f0834d000e27dc123816d0bf6226447f811b01f22a342398a2f086220dc0db81bd14be52f45cf8a4b06d60f4470940f9aac21d541f08457024203e456141218f96182c09c849b024104e61f084e9048a2b1a090c821048e) (q (ReplayFast.packedGroup 6 0x6c9f580dd27260d1c4cc401d803a4e4c13d8277005210148a7801b01ba0d141a4831514f6020e36292248053007406e9393068a27aa00ec27b0036037413b8029003a035459e808313120d4c4fd80f50d8a09dc13d831d22bd03d600d827704f61b141834083880a04e200dc029003a05cc04180f50036170ca27808300360664221816f13d6172c53b416f868a0372041c17302ce110c06e8345068e267a00dc01b08860374041834514ad020e0b980dd04f60bac910816f010648920b7c27b04ee05cc06e82eb062a453a041c4b70271006e06e834504f605cc13b8279033e006c0b7817304ee09ec0bb8083229d05de19380dc803709f413d83f30396030422189eb0332006c53985c902ee290411381b707ea1e9c0b980dd086209e425b861b24a648848f58a7707620cb440d8a9e833f04e40b9c199088609f413d840d082205cc21789ea8333037422183451505065e06e827704f209ec8a78327228505f671580dc82ef09f413c827b07ea0fcc402949882df472c8a1830923dd059e0688138828f08a4222411b931a037207ac0d50271037608d814701ba559c0bb80f509d6065c4d840dd8236037413c827b2ace4dbc19c89b104564a3c1ae899e81bb037407b817d023609e413d936f067208ac5d28a09088a09dc31a80290c8609ec00e9435084203543648cbc81bb051c0be811b03320d9c1ee843b01ea065c50b816701ba095413b827904f61ca419c880b0d96201c11982390942293c0b783c905ba02644eb416f904e10ac48a8c3d1f9e22ec2e1856b11d2136c26c8463091a159c2df8ab9158a1d8c0b782e28333046c1b3827d04f209ec394936f0672201c10e8a6281eb03d413c827b26de2a520a3c1470236065c566827904f6559c19c89ad04560d9c9478a76832f09e413d936e82fb046c13c827b26de046c07a956702fa065c0bb89b109d62a520cbc27904ee3bda0bec11b2ace051c5668365135905de0a3811b01ea05f40bb89ac82fb051c08d80f509de13b4547417789d226920b9ca83080e295a0b3ca7b07fe298a07ac0f50dd20d020a3d43d0236559c13c827b26de0ce41158029003a51e406a827704f632f431a86430d9104e613b827b027204ee83f8301229d04e617e83132139046e13b827902360b7c5014121aa6e0ef208dc27704f2036200dc1d70035043e12685cb16d1043640284132bf60fda07cc3f707e61abc50e40e597f209cc5f240d78f362052066c68d08b2188c602402b8cde194c15c868e804b1d9c340401f808a047c9df8460803709f413d87c707f5001e003835d019a001c1a4835f06ba006c4c94007821e50ac003801f02e60ee2003c007021e007c07280250c76006c10a82af08860b7c3838399264d007e072801f000e182c07c80d7021a048452889b30056046caf98abb13b22b3c0b78253033a215c44c83b5051a28dc1aa801a824304841aa80cc8243009431d82ad132a0484a1584328243007c00d8215132650c414693cd2089043607b810c81f301dc07c40e581ca043e2e880070b1a2ab2072c10f01ca50aca00940301b20d14502410f81ca043c0b980070ed652ac1dc410f81ca03e404b962881cb001c10a876b0f3e097c1c78442803f007c0b980e4803f0394003801f0b3219d200fc01f130e18644ec834728562702072c0e5021b001c22985d10b324fb2072c0cd003e046c4df80e528560d2c4e040e5803e26fc1b189d8819b556410a401f81f2007c0039559042a0f4c04b80cc80571374003401f803e0614015864105f203e49e6810d003653a41e480e4821b1744003858d14560d1c4d440f988a61212070c4430716097a029d33b165d007e00f83c900a60384072c99501ca0d3c51040e581ca50ac52840e586ce2652070c01f0792014c1e980e128560d7452840e1940e009431d82af2b8d014e003801f04a20f4c02980e501f21dac070845708aa079c08681731355043600383750b220a64086834514650436003876b079e1a0c19581670856182c086800706ea164414c832b046200ac32082f707e610641a289e281f3001c1ba832b02ce1dac1e78457085611540f3860b1422263c50f881d0f5a03e4509810d0b8a277c20c940307421034397950281f357cc00340e586b6007a070c5930f45014e00f83d30792001c029847301c203745228a0d05320dd42c840e1803e0f241e980e1140e05cc4ca40e1803e0f241e98053000e0dd42c8829901af001c066cc0f141d014e02980cd01ae001c015864108a6115406d80dd14520cac1ba80e0819b001c029876b01ae03341f180f9021e03940b98a0c821f001c3cf874f145503e64c980e5134d038611884e7100e51fa066c053000e00ac985835d146e0cac1ba80e50462164454b8121100e03341fd40539442036c072899507be291200fc2570429001e00f800713e6051c00f8053000e10742f883b2803f007c0038a5d08ae11540f38139021e03e41eb80e1000e182c55185c708163d9209cc05302760852070c0e1000e2aa207cc007139a03e408dc453012a121207cc05301f217c40ec8053003e001c52e841d076503e6029849d01c2043c003814701f2046c55189a913e62734554813902fa291c0bb821506c2283c6528299069e28aa0bbc263101d04e606b826e81f3001c07c8138828f007c0038a5c8277105c2214139800e) (ReplayFast.packedGroup 6 0x36475c420f8d2e1a647588c1b1d2106ce00f85c30a81069e30186011e8e3e447ff40d997263a52066c2b92935030e6f88e231e69007e0d980c30b2e0a2c008801f05860e0c06680d9040653c206cc0c30b2e0334008801f05860e0c04c93d2819b030c0d983630bfe180c066401f818606cc1b185ff0c06007c066c7490b35007e7ab80c30b2e00440c2801f1bea0b14aba401f830a00447ab865101864cbc7af81b30b2e0a2c1b187cb034e21c473c801f118607a44168f530fde0e647b780d90dee03320d9c0c30b2e004411e85ff0c0608bc1b683b50366083c1828793077a06bc1c1839d05723a62107c0c306da06cc2cb823d00220904117823718120b0c1c1820f01320ec2107c36d076a0d8c10785ff045e18041c241b3848208f42ff8603045e08dc0d983051f5230241a08e0a877b17fc301809906090ee66048e0b031639f21dac20f0bfe18042d043b3831a063c6fa43b1841e2e5a1c1c20f0bfe18041c143a98bfe180c3bd8cac870b0f5c46d8b4a8707309c65485c7194d0db6061874906c50d060088597049b06dc71140c39012170c1b187f5049a12d43628241045e18040618da706be044c5b640c3841e20242e183630fea1b141268605096a0db412085ff045e171c6bf80c306820e0a061c2410bfe08bc71d80c30707044c5b7436d848208bc631835f02262c121b1c20f0706319a126c20f0b8620242ff86010706319c3fc86c506c60934631835d08422d2a126c8090b86083c1c18c670ff21b1435a85ff0c06180430283850b8e09346cd8d7d06da369c412835d1696105c69f842d037a0ea42698edd07610ea641286010c06366c1d48949124a184c2b783b1a8622fea1d4c6010c0a35f4366882510221bfc1af81c306922db414585cf19dd0e1640485c3041e0e0c63387f90d8a17fc6d685ff08420e121b1c8090b86083c1c18c670ff21b142ff8363084236b41c2c35d1aad0e0e10785ff0c020e0c7a78c60870717fc30085cb0b9236921b1c6c506c6171c1b68fd686c71b14107860518c6316c2748fd6841f083c117841f0b8608dc1b1820b01a218041c283831aaa0d6c5b64385841e08bc20f84250b8608dc1b1820b01a20e145ba4383841e08bc20f85c3046e0d8c10580d10bfe17141c1439580862c3a1c6c65b17350e0e5b7835b1aad0de6385870f0e224f1479d4363841e04dc1008157073617fc301880d040a1e7c18293c91c89083e11b85c306c6083c1bc8f7d2af60e0c2e28b75263a0e161ad8d5c870718046d5840d286a35521bcc20f1efa0d8c1bc8383101217fc2068407070a167c1ca8d4118362f7a1c2c5ff0c020e121bcc20f0b8608bc11b820d1efe3fb2107c3630b8608bc11b820d1efe55ec2ff8379041e3e041c68db0870b50d46b3420f846e170cabd836306f217fc3028d7f06c608dc2e1957b06f20e0c117820f0bfe18046d28b6f0b3e0d041c283958bfe3dec1c6c407081a350498f8d56870b204425a8702870717fc6d843798c0a0de42e28d8309d62dd21bcc6010c0a2db42758d7c86c7170c1178237041a20241b187fa86db18043028c5d1af90d9e02c81c286c7202409b820500263ba42d5436183d23e02054c543015214ea1a9c05900b6070a1a7c64f0ca63b621a6c70f0e223e940cccb931e69051e95d829917520a0c142819904460aaa086c10d028e0f021a5c6bd0d8607c21a0c4eb09da36b2197c04929b90cb63a6873d03e10c76383950b043d0c2e2b7880283f707ec9a54309823e1412183c7bb2909046e5d2811a860b076c18542f78b321e8a175c0bd0d620bda171c37b00610b7602d81031f9a3e52000c001001a050a12acdf308d9042608f850680ff006c21a825500fe042c084837b073e0fdc404933483cf55bc25981e685831a4c30f8690856700dc71440c78cee2f5a003c007018d068600381a08163001c05842ab800e53fa151c00711ed0a3e00384a883ab001c0ea428d800e174a13ec007054509ee0038bd284f3001ca644273800e1aea137c007180d057e003815e825f001c0974265800e29ba12bc00715cd0956003875084a3001c1c14249800e0a3a122c0072a0908c6003956c8453001caaa4155800e0552113c0071ec1088e003906c843f001c9f3421d800e4a5a10dc00726f5085e00387b8842b001c99241f3800e4c8a03fc00700fd00c6003803083e3001c32441efa5b2509a0f6c1ed05fa52ba0f6d1570602421a0e6c1cd262d07ae00384391c064de4a8c41e5800e022c2798112839b0c4c18a90ea83931da4ace416f849a05ba0e2c24d09c50706020845a836f0b0461f41678c8e059a041c647010506d63dd94ca833f194c627419982f21b820cbc0b3186505de003832501ba50120b9c3cd0b5905be40d877e82cf1dbc0f941399036264207ac6cd1341020e3b7838480db091c51240298792471a00ed44900d9006e13d827701ea037401482eb229e007400d83150105007607a816f02ce0072014c27d04f6006c9f5802881eb007407a80d101ea007400d85f11c7255ea076c0ed110903d60b980f5027205bc00e801b0d8a17c43fe875514d505ce09c817307fe267a0b9c27d04f6006c9f58999027203d452b416f803a006c9cb962c8273006c9cb801c81eb0d3c06e401d803a0bfc17e8196803b09f413d801b27d60074014c02902de295a014c27d04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x38e007809f096e1f52055c7791bdd02a6008856b06a611a411e85ff0c0608bc43881ad0566076c1484043801e027c2998fa8807300e402c82b700f5007e5788aef0ada2bd2009ceb90a8e169a007c043001e165c101801100263a645a88f568027003c2cb8043003e14dc101813700220b0c1dc87930736004c1938ea6801f010c1018011003e0d3c007852b015202ac7538eb91db203363878560815702a4021800f003e14ac1018011069e11a4167949b1f7e3e943c4870f01561a3a054c043040600441a78e991eae0b2ca4d400f8022152c0218203003e170c0078e991ee63d5c054870b0719003e00f80430022152c101834f08d2170c11e80a906da18e43858baf01563c94347800f056220ac15640ab8086080c008834f127624e4464894108b239b47df4043803e170c0218543028202ac02180e303662e4c43880cd031600443288e79008a0f541f0847f07c5050605580430366038c5c98871019a062c0088fbf1bfe3cd4327878909aa0f7a071c04303662e4c1d24043815621c4066818b002211a42cb82c301c605741e88141033211fc0d28ea70086530a0d2c0110ca239e4a4d88c32b6e3aaa0ccc0111bfe244c6f3415d81c603340088597058602ac438818b028205747538dff0ca639fc23f88730b063e620aec14101c603340088597058602ac438818b0ca239e4a4d88c11bce4cb423f84ad1d550506117801f01c60e6422286650a52203411e859705160f0c0558871019a062c0c2858d12e21d0c1c987d9028237fc1e68df8828308bc22282771022090404b827d0349038e066801110e202ac0c7801f0b86180c30081411d823ea40718e79008a04644658855028a07a41cc8f84828302ac43880cd031e165c00882c30ca6526c7d440cd90e2004400f85c30c0618047ab86510282150c0718597023206640668e98828321c40088f571cf2230c41688c71282232c43d88c1008a1944225846902ba1a34376835103663dcc0a08b931e5e09d438893d912f624ac39b8e991ede1a543e582850d910d4643880111eae19440ae835129363a621a8c01f0a523d7c08f8199873200447ab8e791196215402295cf1ea5057600882b102820afc2cb414190e200447ab8e79118e25040d98f7317263cbc4b087111c5a25ec7b7942d074902ae05588710332007c2ff86010eaa05740b18b9c815706642cb801101560ae43298e7f2b2621e408c88530b620d840a04199802202ac329801f0b860d441678385026e3a5c2a0949b03310e16438801101560d44167880d0f3e194c00f85ff0c02526c7df878902ba058c5d18c130b8e30621a8c0110156194c7ab8f73008e3874465887b05964f62061cb931e5d02ae05580c306a237fa1b3c3ab07263cd21a8c3850b2e0a2c1b380a50406030c00885c31022090411782371eae0b0c1cc8445041a3ddc7c4833f03d20d4421e809917290e161b380a50406030c008801f0b8608f44068f570a823efc5c983c11e6a1c44736894b022e3c041d5838486cf3a9c061c0c3008a0c9e05280110ca20c9c22c40c38022194423088c3105a02ac0618203014a0f541f4836707e239d41fa83f308b90fd600f85c30a7a2e4c79f43f383b2007c2ff86010b1e1d545ce43f187263cba1b3c0a506ce00421f4c0110ca202ac00f85c30a82150c5c983e108fe0f8ca078f2e87c7230c41688c1265a11a4161868f0f123d2c7ea83ab09590f860088df51c3637c43c484d487ab0294101801f0b86165c2a085430b1e0f7c1ea8df487bf08f4406801f0406170c2cb854117260f040088385a7ee003a061c0110ca21184193813701863a640088651003e1184461882d1196215423482c31cea1a3c76087891db214a41e743279d32230c41680110ca211a400f887101860b0c73a868f1d821e2429b8ed881873a64461882d002211a42cb8ed90f120b5483840ab818602941938ea7007602aa193c011064e0b6400f80c310e211a401c865301560f7c02c807b2af2211c7df893d0a6e3c941c243df88ca165c02d95791f7d02ae008832705b211a41a08e23064255d4465878901550c9e06180a500223d5c74c8e2300760b444e788cb064e2daa055c0ab064f211cade40c3826e0c9c1ef8b930022030c7ab8f2f06cf1944a0740c3826e0c9c1ef8b93006e01dc00881df1086211c9b088cb18be030a0efc2d9006e01ec0ef836687bf06cc7af83411f490c9e008813709f606cc2cb82c5064e55d47ab4327802204dc03b84fb0366165c02c8037058a01ec41f932d0ec20f7c2cf83e118360d041938f1687c33d6c1a08f9c87bf08f42cb828b045e04dc0d5860105ca2ec21eacb930bfe180c30083d5023204742928df11e961c2c0c5865b1076117446381d9128250ec5ce43d587be0f5442688c1028620ec0c58e1a87bf37c47a5818b2b310f5608b83df0e220f5478043df9c36062c9f143d58cb620ecacc88c707a257021e9c3d3008a00ec6f143d39ce200dc6ff436198160e3c3ec41419816050408f8360879f3ae480d8e58879b07a405343c798ca077a1dec8f511b10ee61c28ec0876b10f47c243b181a240ea1c2d49d1f510e0e120823d045e08dc1dc431f88d23b0a009c01108d200ac49d88c91c423ddc18f8fb9072a004a053c045014d0db62e1801f01521c2c8098fa9071a3b021b1cf9d18363c5a06cc70f0e22) (ReplayFast.packedGroup 6 0x4432787870e6a241c2bc403d808600e42b585ff0c062034302803d1b0e2fcc2b8879d1b2500f67d08043007a00e47df834d002a003c04f85ff0c0201ec2328f9904e251c4334891b0022193c3c38ad10e6a371c4a5894d125620b4247831f1f3a1bd42588fb880f7003c04f84c71f3a018e60d84b101563c5c7dc830f1c6d010e01c856b101a1e7401c8fbf069a180c30280110c9e1e1c39a894d105a0c7c021806306162fda031c4e91f41010e01c8fbf0c9e1e1c1a68735129a20b418f86ed002a17fc30280952a4a3e8201ec0390ad63efc1a680150bfe180c40680110f3a193c3c383050e6a253404a8099105a4c4c1d48365063d00e600a803d1eae00442cb82c300863ea423f8f99007238dc007809f096e3ee40558f9d1022181404c8fa10e02131c37a8ca280870054007809f047a08bc406856b035e1e8c29c8099075100f601c8e3701563e7400a800f013e3d5c01e80431f5212dc9e4847f1f721de47cc80110b2e193423482c31f421a3c99b8916807b3d5c007809f101217fc301822f046e00f418285391ce200442cb84690f260e54753839908f64a3c2f68c491eed00f62b58062807300f43a7803d008601ec007809f0a7239c411e880d0022165c234828b1eae0f0c3c9818f072a00e45ea407b801e027c01e85390a6608f411781ae807b081401e81371f5208f42ff8603045e018c0d7830480c720343d1403d80f6081401e806280f7028c050836280c7003c04f8aa51f4a047c00a847f1f32165c0318f5700220b0c1388451105220cc4398883033e12b401cc3671d4d005600a807b058e00e46ff949d0029016e1bc872a807301ec00a82cd293a3e8400a807b059a527401c8fbf0cba016c007809f01fe02a425b8e3680b72bfc583805b08c902a603d8015059a52747d080e301520042071cfb91c6e039425e4039807204dc071801500f60424008834101523e82084c01500f60b3401c800f013e1be425e8c1b293a3c5c7bb830d1f7100e603d8015059a527400a807b1ce2062c01c4015802200546f3807b05b211a4753832106821e2476c40e59836274a06dc00f013e506c7f68aa517263fd40ee8f388157003c259809e815311a4007809f1bfe0b4456b8875105a3b3425b8fb880f737d400a8e991eae2bf400840398022165c01c8ad6802b029411b8241015608f411780151ebe036c604807b056237d401b83b3023e050c42788352b7a0acc02c8b6a802b005405480ab1ee6003c04f8241047a08bc11b86711726149c7328f2f18123d5c1d981dc80f7203400a80ab1ebe036c3d086030bfe01ec11b8241047a08bc604823f015237d40728f59046e090411e822f18123d7c7b98f570a7e00ec70b839111820ef479740e588c60af45b540db802a02ac7b9870f015237d4007809f0bea14d47ab8e6507a6196c9fd8e17023e230446588c708be4cb447a8855128206240848309028a1cdc0df8817090a118c5b580e517ca0b1402c87611cc6241470080db11e102ae09e811d0282048c055807b002a004405282d903be2edc42387891196388c7df41418246062c052413d815601ec00a880d0f4205040cc813d070506660a0880d002a1e8409180ab00f608f4117880d251e25c416983c117560e2c1da4141802a01ec0558123101a1e842ff860305a608fa09ec23d045e20341c8839703c5048e00a8e1b015602a4007809f048217fc11786050246149c29a83d31bfe38246f1865b023e1c3c947845f0332045470383d907ae2c5c64c84eb1921048e40680150f42386c705878b0156180c2ff807b047e08f4117928f12e20aec1e08c0d06d60e2c0a08df90a8e10f46b1411d8b1a02a2055c0a9002a003c04f8011014a04742a587890a4e02aa08ec0a5002a20343cf801102460ac403d80a9001e027c11e813d031600dc5f681ab035a3e4c1c583c11e962f5408e83ab02860f1c0e141ad881610345d185ef184106ae052813d031600dc00882b10c9e4edca6381c2827b004423480150562386c327813d1be21c4434586fd1c0d04f600880151c36193c23482b106d605043878e6d01bf24dc4a640ab9c363efc802811f1dd502a600a823d0bfe180c11780a9040606ac2cd8305070600442a58c008153005427f407b84064f4a00ac011001e027c5528015014a080c054807b00863d5c1e98dff1f4a063c15482c306a6144203dc0a5040602a47ab822f047a080c0d580a5002a02ac1628353006e003c04f8aa5031601ec41f932d1cc60eac06f83931e75037e00a82c5014a062c1a9803700f620fc9968e630756210c9b0800f013e17fc300811f055204f406f81d90c9a17cc3f683931e8d037e08f8451031600541628353006e09c4234800f013e17fc117860100f620fc4218847265a20a49b088a5127a398c3b080df027a0f6c34783af079607640dd878f0be64d143f8844517d102ae05282031bfe02a6117823d03560054234800f013e2a942ff8603008a19440d980a91bea06b416180ab0b3502a6328822f047a06ac23485ff0c060b1405481b70b361de419041b7848208f41178237049a30220d9c015001e027c5528241047a08bc11b8533035a0d4c71182c5119606dc42382b3181106b60228df51c12382c73a89e90551069646781f0833337fc9fd8e1a82bb112c2268f988283180c3008df11f22382201cc83d0071)) (q (ReplayFast.packedGroup 6 0xbdc25a82730e5e15ac8c48ba7230a50cc12984c90a0105d617e8015026205b6a4e921a8283050c9c9813f90024d8a00ac015246604fa03fc32d264d005617f831100fe457409f939326c60c4417f831900fe457c091843d05aa00543628f04827f0bfc188807f062e41e418c915f0286051409f84b5028245520b4d3ab0f7e017c157414185621bb48ae8779058224ec4648935119a072416f93a3280e454c8ab800922a104fe091843d0286110cad2802f05fe0c4403f831720f20c648af915d05ce1e4c8ac84b522aa11fc8ab84df22a6131c5a9834719ad002632884c70012118203fc123087a006c03f951f2b421aa401080b701760bd40b4939302da05d40bc8141027d05e63de86c104de00e436d827282eb05a40b6939300fe547c05b8123246600bc21e9477027f50cc2088e47185e0d0c09f416d82d24e4c03f9523290e4d8a0b4c07f0d520bd4a8f80bb028605140aec02102830b7c049c7070036201c033821f2b22024a03fc3232bd201fc0a0814280ff0c8c05982f32bd201fa07cc01b00620abc0e7838101f101fe381807f028b110c81d407f864601fc1734143888622020a0d3930e0a4d8a091c12306220bfc18c8317229a45f4a91907c802b4e4c00d8015247d04fe6128345184504f64bc96168263048c16382d52319048e8b582fd062a0c4c90492732a4642ca08fcde9074904761e283f9121104363c48e6d05aa253441682c0821305e409a40ff84565252073c43702ea00aa072c26101d600aa071c3750826043206fd3d70d5212f206dc2ed03a652dc9a040d98e86068206bc76b0f3d0006000832e818f000406340c38002035a055c00103d501ce00080728153000407340a780021c92052c0010905028e00087228143000438e409f800230e203dc001044d018e000813080c300040fa405f800219f202dc0011d05010e000821c807b000499a403980022052015c0010485005612d82448027193c06f87348023424c16d9032801f0fac1ba8c6c800300ac0088001007200f402384691941000601c80010ca20042000c0ab000200f401c8015001e027c0088871014a11a43388eb108b2230446388cd2676250402181c30b2e131c76c846b001a1cd40098779027e3b02021c039007a004400080a508b2230c41688c1119a02ac7588469002a245c755847f1d823c9474c402b80021f52006c6270c4a125c005846c8003016c007809f0022000460d84b1015600341618f0d1c5a0c3c7b7400d800202ac007809f096212342cb800d2056395418788fa801b00442cb80010156003c04f84b1183600ac006806300861e1c8078f21061e3912015c039008a0044a7788c712821e24736870f008500362b580010156003c04f84b1183600e40068043005606140ee80c31ebd010e007809f000212c401e8039008a0044a7788c3105a194423486890e561bd438881a68057003c04f87792792149c71f8f1d061e3ffa006c001091a00e4022801129de231c4a088cb10aa230447a8651002a01dc0214001807a00e4022801129de230c416865108d200340008fe70dea1a2401585970a063faa021c11f0e1e4da42728b0328360c24123947502da217a015c011057e016a000c811001a1c0401c8045002253bc462937d118620b446588550ca211a402d813708960054007809f0bfe180c021802b0d1200040e1827105723b4c755820f0d7211fc0b48ec11db21a7455283ce80030034021802b007a00e4022801129de230c47688cb10aa2304466846900b60ac400a8917098e392c23684f500d2000425e80f7030a50a2015c03d0072011400894ef118620b446088cd08d2016c37a86871da600ac0e18597098e40ac236872b0016189c2854043807a00e4022801129de230c47688cb10aa2304466846900b6005437e82bf0386392c263846d09ea000407b81851a49003602d82b1002a010c5b1807b0022016c15f8dd3007a00e4022801129de230c47688c71282230499d88cd0ca211a402d81c30b2e131c76c846d01b2002c006806100be396c3958737092a029c343854909e1010e02d82b100863ac403dc011007a00e402294ef118620b431e405b8072011402d94ef0021016e461882d007a00e400884690ca2383a01ec03d00b63fba031c0390ca239e446588c710aa2504031405b8072003c04f807b0ef216340508fed154a19c45c98ff500b639da050c07b0ef20054008846908fe3f1401c80a11fea165c7ae82c31d1a41c475a893b014a232473c40a180f61de401c870f0e564fec05280471d6901ee01c80150022194423f8fc51bb200f403b800f013e17fc30185f5027e39dc02280db030a166c299852708c23fd47f688c11196231c387811f119a23d442a89410a0a13940a28e6d160615340df8247033a215c487883728ea017c269895280c700e40228137001e027c2ff860109f64da4581853f0f2900f63c28011038600e4328803d1d6a029406d818f1eb900f65a88039801e027c01c84b71c6e00f403183131d4d018e01c804396c6005201ecf89002a2044120822f012e026401e8ea71a4a169201ec00f013e00e425b83131c6d00e67d080391f7e0d3401e8fa9002a11fc0ae8f9900863e747dc86550d2e131c408860500221c0423486f5152621bc12a88e10016125a021c00f00c6027a01ec0391f7e0d34021803d030a) (q (ReplayFast.packedGroup 6 0x2cc35893b303ce12ba062c00500360004004918f0606453c0598069002a0cd419991870df654640558099053245ac98e8377023902ae0248eef0136097405540098002001400a80092319028648b88d711a220e4477817f06ae0d6427a4009814250ac00440a1a30e1bf4192814d2286022e14991808013006c0048149012e01cc0d34009a30e12d492684430092015c8b5829901320ac425a91850dfa006c08e8779058224d449d9181119a2324328800908c2460c02280cb08fe43bc13f934102be363202bc0691dde503404d4035911a0da2002c015285600540028111012e000c9ba8081011600040ae80eb0226096c71c8123027600d483f908721061bf4793805708160d546144057a0fe006c6a78c55098e10148428d37017a0b8c9dd40358002057418b918100020014088809700060c5c8c1866d230e1bf400a93750102022c075812302763c4400d814106aa353c0ba80bd17b24ecc25880312ade144c6ac402d8872015a002c001006a0c5c8438005205a422c37e8485005a42040989076805b000409d8015006a0c5c8438005205a040c84586fd210200b4262806b830e388a02ac2e7163d00b6a038335091615ec3838b70800b000401a831700aa420c8459087002a0c948408651005a41dc002817f10fa3e52016c069000204ec00a8335006a0c5c845805521064dd48438f1100d61c1c016406b8ca2006c15880911f2a24d449d88cd1192002484280bd17b24ecc258803103ae1f1cab783f70a32144c290402d8dfa3bbc9cd802d006a0c5c00082d520f901560008035062e04ec788801500060ac484590870dfa0c948408055052641da02ac47f2112000c04882b100d6422c84386fd00360ccc19a867f20fa1e4c16089351276045c486805529f2036c018843900ae04641ee908f052e0dec83d40558cfe421ca0385450e0e10e402a80578142068202ad089211641f43c987a52a4a181c2ba4035800200d48a1814d20fe463433791870dfa05048c040358002005483f812f230240f48c683251d3e3a6c005918680530da401482c08017194401a80fd05ae1bf475b807d1c02232c461800b00ae0154424888d105a23b40628369058213e412583d70ae61ab47b288bb03c20892097c001230200048c6801520fe461c32883250dfa040475b88cb11862234416812f2b8a0b041b491830ef210ec00182990132248c8b5412f85aa45aa095c12f07ed01c6098835f16110186059806103f201c403d4001800204aa0b6c183005504ae18883152592225c958406580522d02000c01528560002029c01b00c9000600a800101d6006c09582fb067e019c01782230e72153c029412b82da0054000831100a604ac04b82b10b1612dc25a949d090a122c9569465249a4a9c95292af280e1bf42bd85532552167c6d3412b82da014c00a800100e602cc2c5801b019e12d4242924d00ea501c948803107024daa039c0b30b160cd407584390036012408581e5039e01cc10a812b20a64eec5df405380020c4c18890cb0222025c32982cb2192044400190c51f2a24ec464805280cb0bec19f86c7005e088c39c854e808709bc0214001835605b42c58311002a0c9400092af254e0b2c32986fd00ca1214245905702064f3c8f384b7096a4ab4a32924d254a2dfca03859f0aa64aa2032c1ab02da0c4400092a7255e1bf432982cb002a0c9425a924d00ca479c33787d1126a24f4996887b26720a02032c0b3096a4a94a8c80cb2546131c98e8b6506b6353a000c31100020194580949c80cb06ac0b68001193e12142c58eef01c64a42000c1ab02da02cc2c580152a32072c0bd8c9f2a3210e47778065000105ee0d5816d0b1602cca8c81cb002a10e40348c9f00035464777825d0001032e065847f00d6012425b80b32a321aa421c801b066619fca03821b263a07e40d6866103421c6c0bd41ad8a862b920d5c3110626430c44b90ca82ab19b40b440018036546400081550d09069ea318f37033f019c0178199abda19e40c4c0b10a9d05b618882fd24460b2c0b6407980b200ec03c883f108e4cb446582950c3e259a0c2c70902f340ec04b936282eb4614263918282d3194478c413b82760bfc18b907882bb463418b908a8263016433782d70076194409841418ca23c6a098d3cf0d1a0d1c7e6412384ce044a049c2610225014e71090c2802b014c00a82e680a7005402980932726057200ac05305d600540a0918501264e4c098809726c6000c2d49183230e131c091414181264e4c02980150262050417380150262014c0499393028205769b181112a461c220a0c313062a0bac04b9363000616a409181412a4608620a0d0c7218a131c864412394363242049c14305ce110c02981230286024404282df01f23c4435482f52a3e02ec049903a8247050c1738143010a024402982df01f2110c09140f9943a02cc31b80f905e5048e0a1903b00a60c4c18a8015219a547c35480bb02ba0bd2029c141246605d400a914f060241fc181918f028204c48c682e705be021425a918500a6110c091405388fe46048c18053230d048e00a81751d3a048c0b481792315014e3288f95098e014c49a41798f2627b20a0c175002a453c00a918d060241fc181918f02864e4c9b186ed0262006c0a087792be60b044bc870704fa423449a880b0db64c9c13f871f2676) (ReplayFast.packedGroup 6 0x6c035800a80f3006c000828500d70c74400400b806a0514221829b000201d400585bd00d6405c12b406b80ea00042de829d01123ca2019c07906320c5c85f400b85320a741928001050a0b6c03a8035051600cc00d804500d603bc06d80070c7e02ac00580812c3e2b92005c08b21664144938926b1e9a3d44005926881170c5c85e903121721bf440980b080d7006c14e8001008a0a6c14c828305b601d401a825701164d04115806b04920ddc04040ab80861b2200ec4850916161400e406b80d60bfc18b909a81171a6c044c1cf002901d601a800100a201d49c2808912f202aa044c06701aa25e47018f8e80fb1c2481d407580fa01d401a87090289020e041835d18d5020e574835f17d5020608e835f124501f603a87090002014401a801b00aa380c06a931d05360a6414e82db090a122c03e94491de625dc00e80890b0a0204986811c81030bfc18c9245209e10f4058407d80a20a6c00d8279053a0a2c0198333002a4ecca7c84b9280e07f410d4075800200d403e866305b6014400d84851dfe19fc03a8081063a1af41a5802f0ede020c1328c75280d02060008035028a01f602884b50cc60b6c00d829d05360154701825701aa12dc13c814f090a122c926820d08e2501c1158553000e0dfc09a4079a1660c6c93940118022062c837406ba1660c049044035806a000403c809700d6044203cd617170e18b4a40848480d700040288035012e121477f801b019201ac0b3867f050a09440f88775093e501a035c035012e121477f800100a2059c035807501f219fc00d8073850a09440f8880510161aca035c01b006a00040288061812e032425a84851dfe0944405877501da501a01ac001006a00040888e39009a0b6c03480032c2e2d1c9ba862f0b7a016600d84bd098602f49d984af0b6a554c018403580b20144075828b0066006cb0b862f00ce380ca318d8f00c24fdc085827b042a00d2030c01b0bd2121403a929104520dd43b640598036025c14e80550bd2518c00a8d8f29f21abc145803300471214011848a80af14cc2cd405580ce00a2029d39302f100ee248818b226500d60e7802a805300bca8582228047501c2ab8038802b0bbc00d828503490026918920d0f1248d2002c02304f5000600a942b005200140048001002a0c9401a8319207a46048a18059057a3ecc0744035a332410c8a582bd00f2040c8d64005805200240008015064a001481e91812286461c08182bd00f100160028015005200d435a800900020bfc0398053066e0b8405f8eee806b03ac029402980ae00d407b800900023f0c242848b020e00a402a8061207a461c8c0918d0076259c16b806b02d22304262862511ea501c2a2855306124622030c057000a00d4064801b019e002424280750062046408380011f86005499085e901a203dc18c8061235a410c8cc91c3026600ec4b382d700d646d40b488c1098a189447a822d280d00a600280350192006c0678009090a01d40188057020e00047e18015264217a406880f705160c94094812700c240f48c0918d231245944b382d71182232c461807d022e223441680290ee101860838009000200541928319208646648e1896705ae232c446808106d24eec4094057806a005400480eb000a0324067801b00ae4d042c5848500c219fc03a802d0062049c1d040819e4e0ac41b4840d081631ca030c4b5249a17a40ac80c9019e12142458075280e00c42a9837b0269015600090f7063243ba01ac0090116000401a8319235a410c08191c31f860b5c02a4035806a022c0028001231e0c0c8a7934b0002002481e801508720014045918f0606453c199806121de00dc8c386fb020646040409390806b022c00480050002005419280d3018a0c648219199063246b408191c31f860b5c7118b0b1196102c01a40c5a07a461c8c0918f0206195c4b386fb0103230c47684f5098a0202058c6fd02062d72045c005002a002425a924d090a122ca03857b05ce2c6a040d187207a040c8c6848509161bf4a03857b16e1015e00d8067005e1a8c0cc4009802a50ac0028049002a006c02b90090102005402b800906320004192808b229602c4158919923863f0c14940a1898e0282058c005002a4024a8c80aba63a3bba045c015000a015c80480492a3212dc029822b038e05da039c01b22be0cec033802f0d461b9c045405780120c6400280490002005421c801b00d2015c075810b012e000c9ba80ab016601cc01891ad233a018c06591a3098e3f0c65183552ab2353a055c01500ae002418c82ff000a000400d915f28c605240cf408b831257b202bc06900120c6400280490002005421c801b00ae02cc9a58333066a00c40558061053a4c7404591ad1f8645f421e943d16ba35bc1cf84eb06f653e46a7408b802a006c01683a680af002418c82ff000a012400080150036457c02b829d008a380c13d93412a3208ac25b81c6808b202c033802f0d4657b4058879e801b01140b4400980121c24006408181d6042c040859d067e00c40e7880702550036000800d228600248c79187002a0c948c686fb057e022a006c001231a0014024801b000200248c78303229e02cc0348031002a0ccc8c386fb0872193406280f70216025c031800323124dd48c184510cda032c8c281750d2e2a4c27a88eb119a4cec006892a8197)))) (q (q (ReplayFast.packedGroup 6 0xc9406e80450872000401e8661073601745dd9461018607b401282fd06262cfc84f4025807e027437e8101004900f60418c0f064a037402286b500021e942b5847f0b2616140209375007a07b405b80250c2a0d6c518403d88720ccc02c803d0d364ecc0748027097607fc0b6403d86660c9406e843905da1064007803104da00f41d2404188fe010418990b5217a42e485b804700f901068b6907d22f645cc8b7804100fb1bf40aa401385ce01dc04b80850132004416f829d0532029c223809105620c9406e8001286a108420980fd0026198406c838f07360174119823902ee04d4a3081190a52022c01f807d0b760274180915121da456432885ae813b42240c7906881170bf4189949d213d01f601f879301e9004e0099461289230dc0f695250f1200fc17e949d245500fe8ae83012115004e00083fd05d2017434d93b30c9618c404e802707120e9409b807d01ca16ec01f80d30322022c189949d215a433c86990d70e22562c086801312960d7c311933b171e2c345a784990b921c9a045c64b022e03348e2919b0382230c41682c10dfa022a066c0cd0a5e12ea066d24d2a4a464c8d280cd2355045e84790812116045c83d40d381a60c4ca4e90b481a745b48bf907d1692458a01fc64b007e034c8de91952372459c08bc7110ac1039608b80e50f261e2cab591c4822f00fc06983ac81fb00042098421005e0f9c07480f7a68208ac94740f5a1120c048ac40f18546047a074c05d0d3618c401381b929c9029e017832501ba10e4041808128c20ccc01680a681cb03c418990bd0f0e4302053c28b06e6019406d954f113a21740b5802f00022b9407283a5001e1a6c01380a681cb04dc0b189b90329036e59d835f1a45034e189949d21a1032e293848081770d7c5ad401185ce025c048832501ba00440228e0301aa50d41bb401185ce024404b84b50002235425b82b1005e380c13d80d5128e080416f829d053202ec20f802f268208e421c83730002109420c957f01f6004424040c58b122b92008c02f15ca15ec0e8877700224e7401c40bb800200bc70180d5040212dc19280dd08721aa419994c1005a018e03180f8816f0d741af86fd16b603d45a9406580020ff41ad835d00c9022e86f8313235d01f629a84ba80d72d0457993b91709007621c8485003a501c19a94f907de00e202cc3ed01761a6a029c32501ba10e435f86c7006b028c0f84033846608e40bb8b3900dd001e19280dd087203ac0a480070d921edc25a848509164934a038585005e20c200dc43903e6039200acb2d2bd9002ea6890b88003006c01a8001002a014c0058059009a0a24033870327263e3a005c01b006a000400a800b168e2d8c00c803280a74d8c09e88808037110c0058015000200d4044801b01d60cfc03382230512006402694a516f6233a01ac015001600040289385006a014c4bc8f8e80a70054000942d00a24e14317800b006a287406d870900a500d6033862f20120cfc19d82f901d64d2c4bc931f1ddd005600a931d00160b9404b8001050a0a0c035803501a640ea01ac01b0052006c01a814f055501e688b9055031a4a52035c00b05ca025c00a931d00d601f403580010506005400d800b05ca025c98e900900aa0cfc13d822b038e17b43848ae480d7005498e800b05ca025c00082830036021413c8079050a01ac81d40798506006ca15900900aa022c13d4033aa3e00ca038c4850ab2122a01ac01b067e0aac1159534806701c4065803500f20c049118033243501660058059016e031403c831b259200cc95840db801603f406d80f701d200cc9118303259100562218014820f2c2c5a68b85171a04e459940fd85fe0c648e89245209e00cc91640f98a822b9207bd05b06064132074d21b06064ac205bd05b063640ca03cd0cb0066430a038c2ff062e4244853902f0066427a02cc319062e40d4873909921aa00ce038834902610056005807905ca061403c8709002900965a083c916b9005603c800b05ca025c03a80330036051c04c808102c202140008283050a0054012873d04460cfc11985bd097a1ac402c40258b7a002c00d83a30f4a4c9c23f833f0556009405b837b06fe037c17c40158036051c03c800b05ca025c03a80330132020460785bd00020a0c1ce81650f4a4c9c092847f004a005479440dba3960c0c8f740c5a1260c6c8f7407980f20312069c01b00d5032e8e583012125031600082830016006c1728179017b0114054c33f055608cc045c33b015609ac1bd8b9e808b1b9c0224075a012546201ad04d060240ca008c6c90c7e1ddc054400b806a002c0088075263a220203ac0750022002c01a931d0e123bba03ac0010022002c03a803500362d1c5b1808b00324c74777944b0d362ca443b82a5069500460058035263a02f403e8011017a1c22008c00105060a6c03a80bd0066002c98e82db006a0a2c00d80c5051a096404180cb00220c6c892818b20b5032e18c831720ea062c81a40c580ea02f42de80010536002c00d8285053200cc98e8035073a055c0a7808104ae0bc405fc26f0f3d02f600580bd263a00d403c903a817b00d403a800b053a50ac00d800101164c740229341015617c4108816315c9022e00d82330456057c104400b806a002c0a18443011502ae331805c8117002c01a8089a8563bba005c001050a) (q (ReplayFast.packedGroup 6 0xfc04f8775077600ac134837100064404333859b073600ec98c40038eea001c777843901d6019c19f83bb0056056c000832501ba0e5c14380310212001c00083971dde09a401d81110986000c06580468077001c777826906e200041fe80c102161214a03946b00760d541ac8d6f2a1235d201dc00107fa009c021835d18d200ec5d54043976a32d46149333197500fe0038eef01d6019c19f802d80b62ca2014cae106be2ed2013c0ad1931006602f82ac801f003c0008007168e006434d841b285602aa011c10f02e6248200acb1d06be32da007c001001e1084209869b01de0bec19a80210032556402c80070e0e2efc15680150136098c0734015800e122c008857b1635003e3548007064a037421c8001001e106c36287e90d8e1a6c00a802104d600e402f80330559003e00782fb066e001c075814a801f0cd41998007001e008c049814a80470cd4383802300d20cd419980070006003c19280dd087200045df8eef005a4f1c68982210226096c21383eb05da0fbc19580390eea0e94025803102a62852011c00f000e0444044400fa85612d4926800f0002162c1f5805d0cc20e92007c0010b161064059804f01d60bec19a8707016600042c58419009e03ac17d839b177e008c19a80eb016610e4002800e804703ac17d83350002065c21c8022804b0e5c1734005802e0012003d42b000d00461538484800f0044013803f000e0c9406e8001072e0a14a1a8029028e518c19d9341051608ac07f8377004a50fc572403f864a037416d80550675001e013800700220c9406e8001072e0e2c142828300520e640a3946306764d0414e822b01de05dc06a928f268203fca318053268208cc11c813506760a2ca31832501ba10e4000803f0b0a303c03184272bea010c9e88217014656fc3594063870e0fec3e3851c807f031401240278002009c20f803e808b10e4063806e807f0044000802708264eccaac82832696001c25e4027800e004419280dd00020a140148027083610949d9803f05b6173c03a84bc807f009c0088283000e00fc00084252696106c9d9804515c9014e3d2808100a5009604183730102019401280da808b17ac260403f807e0004013841b276601140088c0f050a0c9406e82e5053a085c0a38029000e10e425c8527090e00e40518062808b00fc0008011004e0a1419280dd05ca0a7410b829b07320e2c1cb8007008a17ac9e84053807a16ec029831b00f1014e0c99030807b4a84029831b0079014e85d8787217900fe0138011050a0c9406e800105ca0a7410b8029087200e414d814707320e2c1cb8007007e028c02987a5090e018e2ad877680a71554183851c807f17a4a438e03007d01162f48285064a037439681f105e200fe12b803582b204d2013c32501ba00040088399050a00a4141838b072e001c158802705b6025c80f82ab067e08e409a8035007e011460787a50b26011c20c8f28808f054425e404586e603ec0658ae4807f081c0c04035864a03741558161006a2b942898c15098100d6000818108325352013c035290e0ddc19280dd006a009ca4382e50516051c1b9803f2c3e020c040806501b6177c012403f806a521c5724027806a000400882e507320e5c003802704761e942c99487007e10649d984be807f0ccc14d829d07320a141c5832501ba10e4213826d05de0bb41f683ef005607c41378257025a1cb2013c03500020044172833305360a74145832501ba051c1cc828500520e2c1cb8439007e0dcc022808103624f542c3802704ae0bb421382590415009e0138171186604d401c80a30eed0116572961f0106019406d80250b12150a01ed30525290096aa7889d10ba00942b9803d011d00fe142838b072e0c9406e843916f60cc4781842705de0bb40f88257014604d201ac00100220b9414d832501ba0a140148e0304ae0ccc1cc828307160e5c21c8035269607ec1038062806b0b9414e832501ba10e406885e902b2109c09a82ef0069001e00880070002198c19280dd084200a405580f6800f0044003832501ba013416d80bc800f0044000838b05ca0c9406e8045000e521c3318047268208cc01f83fb08362eea023c011000e521c000839905ca0a7419280dd008a0e5c05587f300a603e2019c7730ede07c2003c01100020e5c331832501ba014402a838b0152380c16d829d000e035420c848b090a162c019934080830c9406e843905da0fb40f9802a80230044023804100fb00042098f291979011e173804124660c9406e9435008d007e2bf835f110e007a03dc33d0d55010691983770081011e02a818080830b9c9198011064a037421c800106e601047458cbd05be0edc14c829b066602043c48793011a073498c81a3035200ac1f68279084e4ecc2144041805e0b9c919818105be0a2c14c837300ee0264041806501b6553c44e885d011e00942f18ae4807f122c24294f9280e15ec572403daa9e22644aa843f004a3f1c05893b8804b18541ae80ba802718bc6c7400f8216162c03d800f07490046173801100260b7c14c829d064a03740228099010a025c04882b10002303c012928f286a1084209822b26821aa419680e8804b0c9406e8045000200943f987ef084a106c0e487a508fe164c9ba826d007a4d0411980ef01e24d3c3a5403d88720ccc02c869b0056009c0c140258106) (ReplayFast.packedGroup 6 0x284907401d800a00040018179083e005ca8c80b50122004422381ef0132006c16f828b002a0074249801f207e015c25c401d8002001400181790826107c223801b002e00749828012803b0c54181915d229a1e248b040158002001400181790826107c223801703de003c00d8077001600540b583d12a9e4c4444e8019020e2174127819c8037000400d84210036005c00186c52075006e00d801d002e046c361831c803b200400d400d8cda003200dcbbf0d6a001400180171f1e02140bc8001083e104c22380130ad6006415a87bf065100662b580050006005c7c782b103de03ec2404017aab2001400180970036006438386db02fa005c91f401b800a000c1b74019aab2000c0028097027d00469a580b308320bca002c00500221c2200bc6d9051e24fa008c0190cc2004400b800502361cf413e40198022005c00286c302361af405f401790020012008c11101a2001438481112ab200440be80032a46001400086c50192033c2f48ee1084e0fec1be837b069600c423c84848023000400180050e1204442f495230d8a3b8400888e307f50046aac8426801721040054007a99a0d7c1a48b36800b0014000841f000a00042108006801f4ddc1af834915c5002e5a08347198d001e001800f000200142098f8f088e238c008943105ce03849b5801f00260c0c18d81ef05ca0a8414f8399000e1214005847d0df608d40838103205d004600780031f1e0014172800108262f2c77f8447004a0ac400384890ad6004c35a831b0606004483590a1205e428c326803705b9004e00083fd0026041c1a38d051a1a30ec0b78cd2802700041fe835f06922bec59b8b2702de2cc2008c0110c3a439a008c30106364912003c0050002107c001800f1f1e0b9c35080af016a000400280070006003c7c782e705ca238c070936b005e221400840078006004c0038f8e802b005403583471a0a331c9dc8bc4802b0d7c1a48b3115c64ee45924013800a004c133800100a209dc00185e9090a122c08a8eff04620b94b0b862d072e0e2c94085530069004e001800f05ce3e3a007d559000b000c81d9363290e000c81d815901924d8c1728015000200141cc805104ee004c030800f053e0a841148baf00e612cc9e84007800e0b9200ac0030762000c9b18001000a0b9414288e3207609dc00984270bd20fec3e287c103e219fc2424013800640ec9b18001001e521c17580b32bd20bcc1f582e526d603b4008d4070909003e001936305ca000c003ceff0909001600182e726c5000ea158003000e003c002802e801f000c07b80078006001c19280dd1dde0154a314005864a0374947822b06724d0433c86e300fd000e00294310005001600380110006003c0008013002e00bc0029559005e1c0c17480011646026c024804d1d16107c00a800080270004009841f0005001601080048027000400380030022004c9fb804d2ab2104c079809a8027004c001800f00f900562108447076e0b5400a4013802202cca8c95590005004600194310006003c0008013002e00bc38180010006004c008801784be0e3c06b40118026000c008821305d2001c0008b230842107c1f2846f002e0d5c1ac8af30032111caa6401980da247445580e312222d3200bc4470029004e00180110426003c00380010e12004c242848b2522058400b858500320cfc0778c33008900660338eed0031005e2b5929105d200040178b23067e03bc2108c3307ca00cc40b943508de00541ab83592a9a2d04579825300450056014801507ca00041fe846f00da24744558413122254cc1af8b1480271c24745934d15d60b5c00d4011802e00040cb800309160044947876b0b0a029400e89588023121400b8001032e00bc008843900721dd40224011801e1c240038027005e122c2b580010026005c0cb800308720cfc223803b07ca375400a802d04ba10540fb801100e200aa01dc439082e00e43ba801080371bf40818b1e802f001c0138003001e006c19b8703000210841f2801700260b240cb8485091615ac0198015005a105410394d4805b0304016846e80671604022402d80020ff40e280b9037a104c647401b802e000400184130b39006600c8484802f0004001800708720ccc013801b002e0ab431b903880374d2c0fd801a804f4c84001401b882a07dc6c7802b0c6e414a001c003001e1c22009c19b270a106400940198916161428a4003800e3bbc00180eb01260c9406e80b3019e006c04a85e88007001c77780eb1c8e001c001800f064a037401693b3165a00640ad84bd1dde000459693b3294e0ba40608197019e027c01381d50369009e00083fd00660d741ac8c8d184a325ca418026806700041fe803306aa35a462a8d7517d64ccc6b7403380020ff40194019800e3bbc0758003000200b4596833f2766003c21c803b022212fc03487eb003100ee9488d8f0c6e4f1c24240338086009a016c00308360002001c0071dde03ac0008003005a109c06880951e0500b613080eb08720fb4020802b019e021c1984003800e3bbc07580010006391c2134003800e3bbc0758e4700020fbc1f682ed05de0fac007832501ba10e4001802d006600e419a83be805b003c00083eb05de0bb41f683ef00060c9406e802d04de0294196879e805b001c0168104800700040038eef01d610e40338039067e))) (q (ReplayFast.packedGroup 3 0xc0c35b847f22a2457400691528013006c00b8003005e00243818f8e801300bc00d8705001200140018001084205e2004c01b0e120022008c01124320bf48be4011862a4852005d34b016610541794009800a000c0bc8447002e07bc04c800f0036000420f84130012004416d83990716048400583d1007a15ac00984bd06360c0c175909a8023000c00d8cbd05ea18dc317863f01bd002600b800303de001415880fb02f2024404c80010022007416d8399071604840028001000605e420f80172a3202d40f7800f001600541e88001000a000c0bc8413083e111c00b81ef003600646348013020e0c0c1a380092422) (q (ReplayFast.packedGroup 2 0x40bc8421000e000c00b8009000a05e4aad94350036046c0008c0f00fa0e6414280bf097a130c25185f2800f0014004800302f250d400b9519016a0004048800b2ab6026400782b10036046c60784130372001c1cc8285264e1e7c05f88050d65001e0018017000e006c002801100f6063c009903f062a) (ReplayFast.packedGroup 0 0x18017003600043848f8e8003006c38480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38119 : (runProg 6 (evenMask 217) (s38119,get4 s38119 0) p38119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h98 h100 h102 h104 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3239 63),Z6670,(R u1 Z3 1)⟩,⟨Z714,Z4188,Z7391,Z714⟩,⟨Z1503,(R Z5040 u42 42),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3501,(R Z6907 u98 98),(R u100 Z174 100)⟩,⟨(R Z888 u26 26),Z4548,(R Z7662 u92 92),(R Z888 u26 26)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),Z5219,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6158 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3719,(R Z7072 u98 98),(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4757,Z7848,(R u24 (R u22 Z1079 22) 24)⟩,⟨(R Z2104 u42 42),Z5500,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z6284 u116 116),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z3954,(R Z7238 u98 98),(R u79 Z557 79)⟩,⟨Z1273,Z4896,Z1273,Z1273⟩,⟨(R u100 Z2273 100),(R Z5820 u42 42),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3080,Z6512,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 Z3270 63),(R Z6705 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),Z4320,Z7440,(R u15 Z735 15)⟩,⟨(R u90 Z1539 90),Z5056,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2511 49),Z6034,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3581,Z6937,(R u1 Z200 1)⟩,⟨Z952,(R Z4654 u42 42),(R Z7687 u92 92),Z952⟩,⟨(R u102 Z1901 102),Z5287,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6192,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3760,Z7124,(R u1 Z426 1)⟩,⟨(R u22 Z1095 22),Z4782,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2133,Z5604,Z2133,Z2133⟩,⟨(R u113 Z2947 113),Z6332,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z593,Z4007,(R Z7269 u116 116),Z593⟩,⟨(R (R u90 Z1336 90) u92 92),Z4918,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2301,(R Z5841 u42 42),Z2301,Z2301⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z6544 u98 98) u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R Z6761 u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z755 79),Z4426,Z7482,(R u79 Z755 79)⟩,⟨Z1629,Z5116,Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z6082,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z247,Z3632,(R Z6981 u92 92),Z247⟩,⟨Z978,Z4694,(R Z7724 u116 116),Z978⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5432,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2790,Z6216,Z2790,Z2790⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3823,(R Z7176 u92 92),(R (R Z482 u26 26) u42 42)⟩,⟨Z1181,Z4835,Z1181,Z1181⟩,⟨(R Z2187 u98 98),(R Z5689 u42 42),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z2998 90),Z6436,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z632 15),Z4064,Z7288,(R u15 Z632 15)⟩,⟨(R Z1390 u92 92),(R Z4959 u42 42),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z5859,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6571,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,(R Z6865 u104 104),(R u1 Z103 1)⟩,⟨(R u79 Z789 79),Z4500,(R Z7624 u116 116),(R u79 Z789 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5174 u42 42),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2572 113),Z6112,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3668,(R Z7028 u116 116),(R u15 Z315 15)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4734,(R (R Z7766 u98 98) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2025 u104 104),Z5461,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z503,Z3868,Z7201,Z503⟩,⟨(R u24 Z1199 24),Z4858,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2236,Z5740,Z2236,Z2236⟩,⟨(R u63 Z3035 63),(R Z6473 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z680,Z4130,(R (R Z7340 u92 92) u116 116),Z680⟩,⟨Z1453,Z5004,Z1453,Z1453⟩,⟨Z2386,Z5958,Z2386,Z2386⟩,⟨Z3201,Z6616,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3255 127),(R Z6680 u116 116),(R u1 Z7 1)⟩,⟨Z718,Z4210,(R Z7423 u92 92),Z718⟩,⟨Z1510,Z5044,Z1510,Z1510⟩,⟨Z2465,Z6008,Z2465,Z2465⟩⟩,⟨⟨Z179,Z3545,Z6912,Z179⟩,⟨(R Z913 u86 86),(R Z4624 u42 42),(R (R (R Z7670 u92 92) u104 104) u116 116),(R Z913 u86 86)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5244,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2668 u36 36),Z6168,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z380,Z3727,Z7102,Z380⟩,⟨(R u22 Z1083 22),Z4764,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2109,Z5505,Z2109,Z2109⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z6292,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z576,Z3978,Z7242,Z576⟩,⟨Z1287,Z4900,Z1287,Z1287⟩,⟨(R u100 Z2279 100),Z5826,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3086,(R Z6522 u116 116),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z6710,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4340,(R Z7448 u98 98),(R u79 Z743 79)⟩,⟨Z1553,Z5070,Z1553,Z1553⟩,⟨(R u49 Z2520 49),Z6042,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3587,Z6944,(R u1 Z211 1)⟩,⟨Z965,(R Z4660 u42 42),(R Z7691 u98 98),Z965⟩,⟨Z1911,(R Z5294 u42 42),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6198,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R Z7132 u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1135 24),Z4802,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2165,(R Z5625 u42 42),Z2165,Z2165⟩,⟨(R u113 Z2956 113),Z6342,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z609,(R Z4024 u42 42),(R Z7274 u104 104),Z609⟩,⟨Z1341,Z4924,Z1341,Z1341⟩,⟨Z2312,(R Z5845 u42 42),Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R Z6552 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R Z6776 u116 116),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4448,(R (R Z7568 u92 92) u98 98),(R u15 Z760 15)⟩,⟨Z1659,Z5136,Z1659,Z1659⟩,⟨(R u113 Z2540 113),(R Z6091 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3639,(R Z6985 u104 104),(R u102 Z277 102)⟩,⟨(R u24 Z982 24),Z4704,(R Z7730 u116 116),(R u24 Z982 24)⟩,⟨Z1980,Z5441,Z1980,Z1980⟩,⟨(R Z2801 u86 86),(R Z6222 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z486,Z3831,(R Z7185 u116 116),Z486⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4841,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2192,(R Z5725 u42 42),Z2192,Z2192⟩,⟨(R u90 Z3004 90),Z6447,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4092,(R Z7295 u92 92),(R u79 Z646 79)⟩,⟨Z1400,Z4965,Z1400,Z1400⟩,⟨Z2358,Z5866,Z2358,Z2358⟩,⟨Z3175,Z6584,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z6884,(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4524,(R (R Z7633 u92 92) u98 98),(R u79 Z793 79)⟩,⟨Z1785,Z5178,Z1785,Z1785⟩,⟨Z2594,Z6126,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3686,(R Z7035 u116 116),(R u79 Z331 79)⟩,⟨Z1023,Z4740,(R Z7823 u104 104),Z1023⟩,⟨Z2038,Z5485,Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z6250,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3875,(R Z7224 u116 116),(R u15 Z517 15)⟩,⟨(R u24 Z1207 24),Z4882,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2241,Z5744,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6480 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,Z4145,Z7348,Z690⟩,⟨Z1471,Z5008,Z1471,Z1471⟩,⟨Z2390,Z5966,Z2390,Z2390⟩,⟨Z3212,Z6627,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3260 127),Z6686,(R u1 Z12 1)⟩,⟨Z722,Z4236,(R (R Z7427 u92 92) u104 104),Z722⟩,⟨(R u22 Z1520 22),Z5048,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2478,(R Z6019 u116 116),Z2478,Z2478⟩⟩,⟨⟨(R u100 Z183 100),Z3555,Z6917,(R u100 Z183 100)⟩,⟨Z937,Z4636,(R Z7678 u92 92),Z937⟩,⟨Z1886,Z5260,Z1886,Z1886⟩,⟨(R Z2672 u36 36),Z6176,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3735,(R (R Z7111 u92 92) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4769,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2115,Z5587,Z2115,Z2115⟩,⟨(R u49 Z2921 49),Z6308,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z584,Z3990,Z7247,Z584⟩,⟨(R u90 Z1322 90),Z4906,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2284,Z5832,Z2284,Z2284⟩,⟨Z3090,Z6530,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R Z6719 u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),Z4354,(R Z7458 u116 116),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5094,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6060,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,(R Z6968 u116 116),(R u65 Z225 65)⟩,⟨Z970,(R Z4672 u42 42),(R Z7695 u98 98),Z970⟩,⟨(R u102 Z1958 102),Z5300,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),Z6204,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3773,(R (R Z7155 u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1155,Z4809,Z1155,Z1155⟩,⟨Z2172,Z5651,Z2172,Z2172⟩,⟨Z2966,Z6408,Z2966,Z2966⟩⟩,⟨⟨(R Z615 u92 92),Z4038,Z7278,(R Z615 u92 92)⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨Z2319,(R Z5849 u42 42),Z2319,Z2319⟩,⟨(R u63 Z3138 63),(R (R Z6559 u98 98) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R Z6818 u92 92),(R u65 Z67 65)⟩,⟨(R u15 Z764 15),Z4460,Z7583,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6098,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3645,(R Z6996 u98 98),(R u102 Z288 102)⟩,⟨Z986,Z4715,(R (R Z7741 u98 98) u104 104),Z986⟩,⟨Z1989,Z5450,Z1989,Z1989⟩,⟨(R u63 Z2820 63),Z6227,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z492,Z3848,(R Z7192 u98 98),Z492⟩,⟨(R u24 Z1191 24),Z4848,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2214,Z5730,Z2214,Z2214⟩,⟨Z3008,(R Z6451 u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z657 79),Z4104,Z7305,(R u79 Z657 79)⟩,⟨Z1404,Z4987,Z1404,Z1404⟩,⟨(R u102 Z2376 102),Z5872,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3191,Z6595,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z6896,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4532,(R (R Z7640 u92 92) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),Z5190,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2606 49),(R Z6132 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3692,Z7048,(R u79 Z341 79)⟩,⟨Z1065,Z4747,(R Z7828 u104 104),Z1065⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5490 u42 42),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),Z6260,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z539 79),Z3881,(R Z7230 u92 92),(R u79 Z539 79)⟩,⟨(R Z1259 u26 26),(R Z4886 u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,Z5748,Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R Z6490 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,Z4160,Z7352,Z695⟩,⟨Z1491,(R Z5029 u42 42),Z1491,Z1491⟩,⟨(R u102 Z2394 102),Z5980,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,(R Z6640 u104 104),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3266 63),Z6700,(R u65 Z20 65)⟩,⟨(R u15 Z729 15),Z4243,(R Z7432 u92 92),(R u15 Z729 15)⟩,⟨(R u90 Z1532 90),Z5052,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2502 u104 104),Z6027,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u100 Z187 100),Z3572,Z6930,(R u100 Z187 100)⟩,⟨Z948,Z4644,(R (R Z7682 u92 92) u116 116),Z948⟩,⟨(R Z1896 u38 38),Z5264,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6188 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z406,Z3746,Z7119,Z406⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4776,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2122,Z5600,Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6316,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z588,Z4002,(R Z7255 u98 98),Z588⟩,⟨(R u90 Z1332 90),(R Z4914 u42 42),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u100 Z2288 100),Z5836,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3096,(R Z6536 u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z6749,(R u1 Z38 1)⟩,⟨(R u79 Z751 79),Z4362,(R (R Z7471 u104 104) u116 116),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5098,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6068,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R (R Z6975 u92 92) u104 104),(R u65 Z233 65)⟩,⟨Z974,Z4682,(R Z7713 u104 104),Z974⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5308,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6212,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z460,Z3797,Z7166,Z460⟩,⟨(R Z1176 u88 88),Z4826,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,Z5661,Z2181,Z2181⟩,⟨Z2992,(R Z6424 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z619 15),Z4046,(R Z7284 u116 116),(R u15 Z619 15)⟩,⟨Z1382,Z4953,Z1382,Z1382⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R Z6564 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z6836 u116 116),(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4472,(R (R Z7594 u98 98) u116 116),(R u79 Z785 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5147,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2548 49),Z6104,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3661,(R Z7017 u104 104),(R u15 Z305 15)⟩,⟨Z990,Z4724,(R (R Z7753 u98 98) u104 104),Z990⟩,⟨Z2001,(R Z5457 u42 42),Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6232,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z498,Z3861,Z7197,Z498⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4854,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2224,(R Z5735 u42 42),Z2224,Z2224⟩,⟨Z3012,(R Z6460 u92 92),Z3012,Z3012⟩⟩,⟨⟨Z671,Z4112,(R Z7332 u92 92),Z671⟩,⟨Z1414,Z4991,Z1414,Z1414⟩,⟨Z2381,(R Z5926 u104 104),Z2381,Z2381⟩,⟨Z3197,Z6607,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3495,Z6902,(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4540,(R (R (R Z7649 u92 92) u98 98) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1801 100),Z5211,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z354,Z3701,(R Z7056 u92 92),Z354⟩,⟨(R Z1074 u86 86),Z4751,(R Z7841 u116 116),(R Z1074 u86 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5494,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2873,Z6272,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R Z7234 u92 92),(R u79 Z550 79)⟩,⟨(R u90 Z1265 90),Z4891,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5752,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3071,Z6500,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4176,(R (R Z7380 u104 104) u116 116),Z708⟩,⟨Z1497,(R Z5036 u42 42),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5988,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u128 128),(R Z6663 u116 116),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3247 63),Z6671,(R u1 Z4 1)⟩,⟨Z715,Z4194,(R Z7395 u116 116),Z715⟩,⟨Z1504,(R Z5041 u42 42),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z175,Z3505,Z6908,Z175⟩,⟨(R u90 Z904 90),Z4550,(R (R Z7667 u92 92) u104 104),(R u90 Z904 90)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5220,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2652,(R Z6160 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u24 Z372 24),Z3722,Z7078,(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4760,(R Z7850 u116 116),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R Z2105 u42 42),Z5502,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6286,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z562,Z3958,Z7239,Z562⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨Z2275,(R Z5822 u42 42),Z2275,Z2275⟩,⟨Z3081,Z6514,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3271 63),(R Z6706 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z738 15),Z4324,(R Z7441 u116 116),(R u15 Z738 15)⟩,⟨Z1542,Z5058,Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6036,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3582,(R Z6939 u104 104),(R u1 Z201 1)⟩,⟨Z960,(R Z4656 u42 42),(R Z7688 u98 98),Z960⟩,⟨(R u102 Z1905 102),Z5289,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),(R Z6194 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R Z7125 u116 116),(R u65 Z434 65)⟩,⟨(R u22 Z1096 22),Z4783,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2134,Z5605,Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z6336,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z600,Z4008,Z7270,Z600⟩,⟨(R (R u90 Z1337 90) u92 92),Z4919,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2302,(R Z5842 u42 42),Z2302,Z2302⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),(R Z6547 u98 98),(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,Z6762,(R u1 Z43 1)⟩,⟨(R u79 Z757 79),Z4428,Z7484,(R u79 Z757 79)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5124,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2536 113),Z6083,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3633,(R Z6982 u98 98),(R u22 Z261 22)⟩,⟨Z979,Z4696,Z7725,Z979⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5436 u42 42),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6218,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3828,Z7177,(R (R Z483 u26 26) u42 42)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4836,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R Z2188 u98 98),Z5702,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u90 Z3001 90),(R Z6438 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z633 15),Z4072,(R Z7290 u116 116),(R u15 Z633 15)⟩,⟨(R Z1392 u92 92),Z4962,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R (R Z6866 u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R u79 Z790 79),Z4502,Z7626,(R u79 Z790 79)⟩,⟨Z1765,(R Z5175 u42 42),Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6120,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3680,Z7029,(R u15 Z318 15)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4736,(R (R Z7767 u98 98) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2027 u104 104),Z5462,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6245 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3869,(R Z7215 u92 92),(R u90 Z504 90)⟩,⟨(R u24 Z1200 24),Z4879,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2237,Z5741,Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R Z6474 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z684,Z4132,(R Z7341 u92 92),Z684⟩,⟨Z1454,(R Z5005 u42 42),Z1454,Z1454⟩,⟨Z2387,Z5960,Z2387,Z2387⟩,⟨Z3203,(R Z6619 u116 116),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3257 127),Z6682,(R u1 Z8 1)⟩,⟨Z719,Z4212,(R (R Z7424 u92 92) u98 98),Z719⟩,⟨(R u22 Z1514 22),Z5045,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2468,Z6012,Z2468,Z2468⟩⟩,⟨⟨(R u100 Z180 100),Z3550,(R Z6914 u116 116),(R u100 Z180 100)⟩,⟨Z917,Z4628,(R (R Z7671 u92 92) u104 104),Z917⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),Z5245,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨Z2669,Z6170,Z2669,Z2669⟩⟩,⟨⟨Z390,Z3729,Z7103,Z390⟩,⟨(R u22 Z1084 22),Z4765,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2110,Z5506,Z2110,Z2110⟩,⟨Z2912,(R Z6302 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z579,Z3980,Z7243,Z579⟩,⟨(R u90 Z1319 90),Z4901,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2281,Z5828,Z2281,Z2281⟩,⟨Z3087,(R Z6524 u116 116),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z6712,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4344 u42 42),(R (R Z7450 u98 98) u116 116),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5089,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3589,Z6945,(R u1 Z212 1)⟩,⟨Z966,(R Z4661 u42 42),(R Z7692 u98 98),Z966⟩,⟨Z1912,(R Z5295 u42 42),Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6200,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R (R Z7134 u98 98) u116 116),(R u65 Z446 65)⟩,⟨(R u24 Z1136 24),(R Z4806 u42 42),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2166,Z5629,Z2166,Z2166⟩,⟨(R u113 Z2958 113),Z6346,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z612 u92 92),Z4032,(R (R Z7275 u104 104) u116 116),(R Z612 u92 92)⟩,⟨Z1343,Z4926,Z1343,Z1343⟩,⟨Z2313,(R Z5846 u42 42),Z2313,Z2313⟩,⟨(R u63 Z3126 63),(R Z6555 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z6777,(R u65 Z63 65)⟩,⟨(R u15 Z761 15),Z4452,(R (R Z7571 u92 92) u104 104),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6092 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u102 Z282 102),Z3641,(R Z6989 u116 116),(R u102 Z282 102)⟩,⟨(R u24 Z983 24),Z4708,(R Z7731 u116 116),(R u24 Z983 24)⟩,⟨Z1981,Z5442,Z1981,Z1981⟩,⟨Z2806,(R Z6223 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u90 Z488 90),Z3842,Z7186,(R u90 Z488 90)⟩,⟨(R u24 Z1187 24),Z4845,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨Z3005,Z6448,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z647 79),(R Z4094 u42 42),Z7296,(R u79 Z647 79)⟩,⟨Z1401,Z4979,Z1401,Z1401⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨Z3177,Z6588,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z6886,(R u65 Z118 65)⟩,⟨(R u79 Z794 79),(R Z4526 u42 42),(R (R Z7636 u92 92) u104 104),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),Z5179,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),Z6128,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3689,Z7036,(R u79 Z334 79)⟩,⟨(R u22 Z1025 22),Z4743,(R (R Z7824 u104 104) u116 116),(R u22 Z1025 22)⟩,⟨Z2039,Z5486,Z2039,Z2039⟩,⟨Z2855,Z6252,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3878,(R Z7227 u92 92),(R u15 Z518 15)⟩,⟨Z1235,(R Z4883 u42 42),Z1235,Z1235⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z4146,Z7349,Z692⟩,⟨Z1478,Z5009,Z1478,Z1478⟩,⟨(R u102 Z2391 102),Z5968,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3213,Z6628,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3261 127),Z6688,(R u1 Z13 1)⟩,⟨Z723,Z4240,(R Z7429 u92 92),Z723⟩,⟨(R u90 Z1527 90),Z5049,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2479,(R Z6020 u116 116),Z2479,Z2479⟩⟩,⟨⟨Z184,Z3559,Z6921,Z184⟩,⟨Z939,Z4637,(R (R Z7679 u92 92) u116 116),Z939⟩,⟨(R Z1892 u38 38),(R Z5261 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2673 u36 36),Z6182,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3737,(R Z7113 u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4771,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2116,(R Z5591 u42 42),Z2116,Z2116⟩,⟨(R u49 Z2926 49),(R Z6310 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z585,Z3992,(R (R Z7250 u98 98) u104 104),Z585⟩,⟨(R u90 Z1323 90),Z4909,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u100 Z2285 100),Z5833,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3091,Z6532,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z6720,Z35⟩,⟨(R u79 Z748 79),Z4356,Z7459,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5095 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6062 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z6971 u92 92),(R u65 Z226 65)⟩,⟨(R u24 Z971 24),Z4676,Z7703,(R u24 Z971 24)⟩,⟨(R u102 Z1959 102),Z5301,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,(R Z6206 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3774,(R Z7156 u104 104),(R u65 Z452 65)⟩,⟨Z1167,Z4810,Z1167,Z1167⟩,⟨Z2174,(R Z5656 u42 42),Z2174,Z2174⟩,⟨Z2976,(R Z6410 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z616 u92 92),Z4040,(R Z7280 u116 116),(R Z616 u92 92)⟩,⟨Z1364,Z4933,Z1364,Z1364⟩,⟨Z2326,(R Z5850 u42 42),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z6560 u98 98) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R (R Z6826 u92 92) u116 116),(R u65 Z69 65)⟩,⟨(R u15 Z765 15),Z4464,Z7584,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5144,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6099,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3647,(R (R Z6998 u98 98) u116 116),(R u102 Z291 102)⟩,⟨(R u24 Z987 24),Z4716,(R (R Z7749 u98 98) u104 104),(R u24 Z987 24)⟩,⟨Z1990,Z5451,Z1990,Z1990⟩,⟨(R u63 Z2821 63),Z6228,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z495 90),Z3854,Z7193,(R u90 Z495 90)⟩,⟨(R u24 Z1192 24),Z4851,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2217,Z5731,Z2217,Z2217⟩,⟨(R u90 Z3009 90),(R Z6452 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4106,(R Z7320 u92 92),(R u79 Z658 79)⟩,⟨Z1411,Z4988,Z1411,Z1411⟩,⟨Z2378,Z5886,Z2378,Z2378⟩,⟨Z3194,Z6599,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R Z6898 u116 116),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4534,(R Z7641 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z5191,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2607 49),Z6136,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3694,Z7049,(R u79 Z343 79)⟩,⟨(R Z1070 u86 86),Z4748,(R (R Z7830 u104 104) u116 116),(R Z1070 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5491 u42 42),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2869 24),Z6264,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u79 Z543 79),Z3882,(R (R Z7231 u92 92) u104 104),(R u79 Z543 79)⟩,⟨(R Z1260 u26 26),(R Z4887 u42 42),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2261,Z5749,Z2261,Z2261⟩,⟨(R u127 Z3062 127),(R Z6492 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z697,(R Z4164 u42 42),(R Z7357 u98 98),Z697⟩,⟨Z1494,Z5032,Z1494,Z1494⟩,⟨Z2397,(R Z5982 u92 92),Z2397,Z2397⟩,⟨Z3223,(R (R Z6644 u104 104) u116 116),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3267 63),(R Z6702 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z730 15),Z4244,(R Z7434 u98 98),(R u15 Z730 15)⟩,⟨(R u90 Z1533 90),Z5053,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6028,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z188,Z3575,(R Z6934 u92 92),Z188⟩,⟨Z949,Z4648,(R Z7684 u92 92),Z949⟩,⟨Z1897,Z5265,Z1897,Z1897⟩,⟨(R u49 Z2712 49),Z6189,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3756,Z7120,(R u1 Z411 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z4777 u42 42),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2125,(R Z5601 u42 42),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6326,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z589,Z4003,(R Z7256 u98 98),Z589⟩,⟨(R u90 Z1333 90),Z4915,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2291,(R Z5838 u42 42),Z2291,Z2291⟩,⟨Z3100,(R Z6539 u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3331,(R Z6752 u92 92),(R u1 Z39 1)⟩,⟨(R u79 Z752 79),Z4364,(R Z7472 u104 104),(R u79 Z752 79)⟩,⟨Z1606,Z5099,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R Z6076 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R Z6977 u92 92),(R u65 Z237 65)⟩,⟨(R u24 Z975 24),Z4684,(R (R Z7715 u104 104) u116 116),(R u24 Z975 24)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5310,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2781,Z6213,Z2781,Z2781⟩⟩,⟨⟨Z470,Z3799,(R Z7170 u116 116),Z470⟩,⟨(R Z1177 u88 88),Z4827,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2183 u98 98),Z5662,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2994,Z6428,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z620 15),Z4048,Z7285,(R u15 Z620 15)⟩,⟨Z1387,Z4954,Z1387,Z1387⟩,⟨Z2343,Z5855,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R Z6566 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z6837,(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z4484,(R Z7613 u104 104),(R u79 Z786 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5165 u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3663,(R (R Z7019 u104 104) u116 116),(R u15 Z308 15)⟩,⟨Z999,Z4728,(R (R Z7760 u98 98) u116 116),Z999⟩,⟨Z2002,Z5458,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z500,Z3863,Z7198,Z500⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4855,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2229,(R Z5736 u42 42),Z2229,Z2229⟩,⟨Z3018,(R Z6464 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z676,Z4116,(R (R Z7333 u92 92) u98 98),Z676⟩,⟨(R Z1415 u26 26),Z4997,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2382 102),Z5935,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3198,Z6610,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3496,Z6904,(R Z165 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4542,(R (R Z7650 u92 92) u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5214,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6150,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3703,Z7063,(R u24 Z363 24)⟩,⟨Z1075,Z4753,(R Z7843 u116 116),Z1075⟩,⟨Z2083,Z5495,Z2083,Z2083⟩,⟨(R u24 Z2875 24),Z6276,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,(R (R Z7235 u92 92) u116 116),(R u79 Z551 79)⟩,⟨(R u90 Z1267 90),Z4892,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2270 100),(R Z5817 u42 42),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3073,Z6504,Z3073,Z3073⟩⟩,⟨⟨Z711,Z4178,(R Z7381 u104 104),Z711⟩,⟨Z1499,(R Z5037 u42 42),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u128 128),(R Z6664 u116 116),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3253 127),Z6672,(R u1 Z5 1)⟩,⟨Z716,Z4196,(R Z7396 u116 116),Z716⟩,⟨(R u22 Z1508 22),Z5042,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5999,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3506,Z6909,(R u100 Z177 100)⟩,⟨(R u90 Z905 90),Z4552,(R (R Z7668 u92 92) u104 104),(R u90 Z905 90)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),Z5221,(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨Z2658,Z6164,Z2658,Z2658⟩⟩,⟨⟨(R u24 Z373 24),Z3724,(R Z7079 u116 116),(R u24 Z373 24)⟩,⟨(R u22 Z1081 22),(R Z4761 u42 42),(R Z7852 u116 116),(R u22 Z1081 22)⟩,⟨(R Z2107 u42 42),Z5503,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6288,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z565,Z3970,Z7240,Z565⟩,⟨Z1277,Z4898,Z1277,Z1277⟩,⟨(R u100 Z2276 100),Z5823,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3082,Z6516,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3272 63),(R Z6707 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),Z4326,Z7442,(R u15 Z741 15)⟩,⟨(R u90 Z1545 90),Z5062,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),Z6038,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3585,Z6941,(R u1 Z206 1)⟩,⟨Z961,(R Z4657 u42 42),(R Z7689 u98 98),Z961⟩,⟨(R u102 Z1906 102),(R Z5292 u42 42),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),(R Z6195 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,Z7126,(R u65 Z437 65)⟩,⟨Z1129,Z4800,Z1129,Z1129⟩,⟨Z2135,Z5606,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6338 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z602,Z4018,(R Z7272 u104 104),Z602⟩,⟨(R (R u90 Z1338 90) u92 92),Z4920,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2303,(R Z5843 u42 42),Z2303,Z2303⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z6548 u98 98),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R Z6767 u92 92),(R u1 Z44 1)⟩,⟨Z758,Z4440,(R Z7486 u116 116),Z758⟩,⟨(R (R Z1656 u88 88) u128 128),Z5127,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2537 113),Z6084,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3635,Z6983,(R Z269 u38 38)⟩,⟨Z980,Z4698,Z7726,Z980⟩,⟨Z1977,Z5439,Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6220,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3829,(R Z7181 u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4837,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2189,Z5705,Z2189,Z2189⟩,⟨Z3002,(R Z6440 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z634 15),Z4076,(R Z7291 u116 116),(R u15 Z634 15)⟩,⟨Z1393,Z4963,Z1393,Z1393⟩,⟨Z2351,Z5863,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6576 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R Z6867 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z791 79),Z4508,(R Z7630 u116 116),(R u79 Z791 79)⟩,⟨Z1782,(R Z5176 u42 42),Z1782,Z1782⟩,⟨(R u113 Z2576 113),(R Z6124 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3682,Z7030,(R u15 Z320 15)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4738,(R Z7781 u104 104),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R Z2028 u104 104),Z5463,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6246 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z507,Z3873,Z7216,Z507⟩,⟨(R u24 Z1201 24),Z4880,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2238,Z5742,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R Z6475 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z688,Z4140,(R Z7342 u92 92),Z688⟩,⟨Z1466,Z5006,Z1466,Z1466⟩,⟨(R u102 Z2388 102),Z5962,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,(R Z6620 u116 116),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3258 127),Z6683,(R u1 Z9 1)⟩,⟨Z720,Z4224,(R Z7425 u92 92),Z720⟩,⟨(R u22 Z1515 22),Z5046,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2475,Z6016,Z2475,Z2475⟩⟩,⟨⟨Z181,Z3551,Z6915,Z181⟩,⟨Z922,Z4632,(R (R Z7672 u92 92) u104 104),Z922⟩,⟨Z1871,Z5247,Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z6172,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z400 u88 88),Z3730,(R Z7104 u116 116),(R Z400 u88 88)⟩,⟨(R u22 Z1085 22),Z4766,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2112,Z5507,Z2112,Z2112⟩,⟨(R u49 Z2917 49),(R Z6304 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z580,Z3982,(R Z7245 u116 116),Z580⟩,⟨(R u90 Z1320 90),Z4902,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u100 Z2282 100),Z5829,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3088,Z6526,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,Z6714,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4348,(R Z7451 u98 98),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6056 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3591,(R Z6961 u98 98),(R u1 Z213 1)⟩,⟨Z967,(R Z4664 u42 42),(R Z7693 u98 98),Z967⟩,⟨Z1913,(R Z5296 u42 42),Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6202,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7135 u98 98),(R u65 Z447 65)⟩,⟨Z1142,Z4807,Z1142,Z1142⟩,⟨Z2168,Z5647,Z2168,Z2168⟩,⟨Z2961,Z6348,Z2961,Z2961⟩⟩,⟨⟨Z613,Z4034,(R Z7276 u104 104),Z613⟩,⟨Z1344,(R Z4930 u42 42),Z1344,Z1344⟩,⟨Z2315,(R Z5847 u42 42),Z2315,Z2315⟩,⟨(R u63 Z3127 63),(R Z6556 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,Z6782,(R u65 Z64 65)⟩,⟨(R u15 Z762 15),Z4456,(R Z7573 u92 92),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5141 u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6094,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z284,Z3642,Z6990,Z284⟩,⟨Z984,Z4710,Z7732,Z984⟩,⟨Z1983,Z5443,Z1983,Z1983⟩,⟨(R u63 Z2814 63),(R Z6224 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z489,Z3843,(R Z7190 u92 92),Z489⟩,⟨(R u24 Z1189 24),Z4846,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2204,Z5728,Z2204,Z2204⟩,⟨(R u90 Z3006 90),(R Z6449 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4096 u42 42),Z7302,(R u79 Z648 79)⟩,⟨Z1402,Z4980,Z1402,Z1402⟩,⟨(R (R Z2369 u38 38) u42 42),Z5869,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3183,(R Z6590 u116 116),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R Z6889 u92 92),(R u65 Z126 65)⟩,⟨Z810,(R Z4528 u42 42),(R Z7638 u92 92),Z810⟩,⟨(R Z1788 u36 36),Z5183,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6130 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3690,Z7038,(R u79 Z335 79)⟩,⟨Z1063,(R Z4744 u42 42),(R Z7825 u104 104),Z1063⟩,⟨Z2040,Z5487,Z2040,Z2040⟩,⟨Z2859,(R Z6254 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3879,(R (R Z7228 u92 92) u98 98),(R u15 Z519 15)⟩,⟨(R Z1256 u26 26),(R Z4884 u42 42),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,Z5746,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,Z4147,(R Z7350 u116 116),Z693⟩,⟨Z1481,Z5010,Z1481,Z1481⟩,⟨(R u102 Z2392 102),Z5970,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3220,(R Z6632 u104 104),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 Z3263 127) u128 128),(R Z6692 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4241,(R Z7430 u92 92),(R u15 Z726 15)⟩,⟨Z1529,Z5050,Z1529,Z1529⟩,⟨Z2493,Z6024,Z2493,Z2493⟩⟩,⟨⟨(R u100 Z185 100),Z3560,Z6927,(R u100 Z185 100)⟩,⟨Z940,Z4638,(R Z7680 u92 92),Z940⟩,⟨(R Z1893 u38 38),Z5262,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6184,Z2700,Z2700⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3739,(R (R Z7115 u92 92) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4772,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2119,Z5595,Z2119,Z2119⟩,⟨(R u49 Z2929 49),(R Z6311 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z586,Z4000,(R Z7252 u98 98),Z586⟩,⟨(R u90 Z1324 90),Z4910,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2286 100),Z5834,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3092,(R Z6534 u98 98),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z6729,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z4358,Z7460,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5096,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6063 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R (R Z6972 u92 92) u98 98),(R u65 Z227 65)⟩,⟨Z972,Z4678,Z7708,Z972⟩,⟨(R u102 Z1960 102),Z5304,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,(R Z6208 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z455,Z3793,Z7159,Z455⟩,⟨Z1168,Z4811,Z1168,Z1168⟩,⟨Z2175,Z5659,Z2175,Z2175⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6412 u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z617 u92 92),Z4042,Z7281,(R Z617 u92 92)⟩,⟨Z1366,Z4934,Z1366,Z1366⟩,⟨Z2329,(R Z5851 u42 42),Z2329,Z2329⟩,⟨Z3149,(R Z6562 u98 98),Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z6827 u92 92),(R u1 Z89 1)⟩,⟨(R u15 Z767 15),Z4468,(R Z7585 u116 116),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5145,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6100,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3649,(R Z6999 u98 98),(R Z294 u86 86)⟩,⟨(R u24 Z988 24),Z4720,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u24 Z988 24)⟩,⟨Z1993,Z5452,Z1993,Z1993⟩,⟨(R u63 Z2823 63),Z6230,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z496,Z3858,Z7194,Z496⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z4852 u42 42),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2218,(R Z5733 u42 42),Z2218,Z2218⟩,⟨(R u90 Z3010 90),(R (R Z6454 u92 92) u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4108,Z7327,(R u79 Z659 79)⟩,⟨Z1412,Z4989,Z1412,Z1412⟩,⟨(R u102 Z2379 102),Z5890,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3195,Z6600,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z6899,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4536,(R (R (R Z7645 u92 92) u98 98) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),Z5209,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3697,(R Z7050 u116 116),(R u79 Z346 79)⟩,⟨(R Z1071 u86 86),Z4749,(R (R Z7831 u104 104) u116 116),(R Z1071 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5492 u42 42),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R Z6266 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z544 79),Z3883,(R Z7232 u92 92),(R u79 Z544 79)⟩,⟨(R u90 Z1262 90),(R Z4888 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5750,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3063 127),(R Z6494 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z702,Z4168,(R (R Z7359 u98 98) u116 116),Z702⟩,⟨Z1495,Z5033,Z1495,Z1495⟩,⟨Z2401,(R Z5984 u92 92),Z2401,Z2401⟩,⟨(R Z3224 u128 128),(R Z6652 u104 104),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3268 63),(R Z6703 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4248,(R Z7437 u104 104),(R u15 Z732 15)⟩,⟨Z1536,Z5054,Z1536,Z1536⟩,⟨(R (R Z2505 u104 104) u128 128),Z6030,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨Z194,Z3578,Z6935,Z194⟩,⟨Z950,(R Z4652 u42 42),(R (R Z7685 u92 92) u116 116),Z950⟩,⟨(R u102 Z1899 102),Z5266,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2713 49),Z6190,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,Z7122,(R u1 Z414 1)⟩,⟨(R u22 Z1093 22),Z4780,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2130,Z5602,Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z6328,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z590,Z4004,Z7263,Z590⟩,⟨(R u90 Z1334 90),Z4916,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2295,(R Z5839 u42 42),Z2295,Z2295⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6540 u98 98),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z6753,(R u1 Z40 1)⟩,⟨(R u79 Z753 79),Z4366,(R Z7480 u116 116),(R u79 Z753 79)⟩,⟨(R u24 Z1617 24),Z5100,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R (R Z6979 u92 92) u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z976 24),Z4688,(R Z7716 u104 104),(R u24 Z976 24)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5311,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u102 Z2782 102),Z6214,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z480 u26 26),Z3800,(R Z7171 u116 116),(R Z480 u26 26)⟩,⟨(R Z1179 u88 88),Z4830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2184 u98 98),Z5684,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u90 Z2995 90),Z6430,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4052,Z7286,(R u15 Z621 15)⟩,⟨(R Z1388 u92 92),Z4955,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6567 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,(R (R Z6841 u98 98) u104 104),(R u1 Z100 1)⟩,⟨(R u79 Z787 79),(R Z4488 u42 42),(R (R Z7615 u104 104) u116 116),(R u79 Z787 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5172 u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2550 49),Z6108,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R Z7020 u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4732,(R Z7761 u98 98),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2003,Z5459,Z2003,Z2003⟩,⟨(R u127 Z2840 127),Z6236,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3864,(R Z7199 u116 116),(R u90 Z501 90)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4856,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2230,(R Z5737 u42 42),Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R (R Z6468 u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z677,Z4120,(R (R Z7336 u92 92) u104 104),Z677⟩,⟨Z1447,Z4999,Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z5942 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,Z6611,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3498,(R Z6905 u92 92),(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4544,(R (R Z7651 u92 92) u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5215 u42 42),Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6152,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3704,(R Z7065 u116 116),(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4755,(R Z7846 u116 116),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2095,Z5496,Z2095,Z2095⟩,⟨(R u24 Z2878 24),Z6280,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3902,(R Z7236 u92 92),(R u79 Z555 79)⟩,⟨(R u90 Z1268 90),Z4894,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2271,(R Z5818 u42 42),Z2271,Z2271⟩,⟨Z3074,(R Z6508 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z712,Z4180,(R Z7389 u116 116),Z712⟩,⟨Z1500,(R Z5038 u42 42),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5991 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u128 128),Z6667,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3254 127),(R Z6678 u116 116),(R u1 Z6 1)⟩,⟨Z717,Z4204,(R Z7420 u116 116),Z717⟩,⟨(R u22 Z1509 22),Z5043,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2454,(R Z6004 u104 104),Z2454,Z2454⟩⟩,⟨⟨Z178,Z3536,(R Z6910 u104 104),Z178⟩,⟨(R u90 Z910 90),(R Z4621 u42 42),(R (R Z7669 u92 92) u104 104),(R u90 Z910 90)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),Z5236,(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨Z2665,Z6167,Z2665,Z2665⟩⟩,⟨⟨Z375,Z3726,Z7080,Z375⟩,⟨(R u22 Z1082 22),Z4762,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2108 u42 42),Z5504,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z6290,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z575,Z3976,(R Z7241 u104 104),Z575⟩,⟨Z1280,Z4899,Z1280,Z1280⟩,⟨(R u100 Z2277 100),Z5824,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3085,Z6520,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3274 63),(R Z6708 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4328,Z7443,(R u79 Z742 79)⟩,⟨(R Z1550 u86 86),(R Z5066 u42 42),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6040,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3586,(R Z6943 u116 116),(R u1 Z207 1)⟩,⟨Z964,(R Z4658 u42 42),(R (R Z7690 u98 98) u104 104),Z964⟩,⟨(R u102 Z1907 102),(R Z5293 u42 42),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2732 113),(R Z6196 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R (R Z7130 u98 98) u104 104),(R u65 Z440 65)⟩,⟨(R u24 Z1130 24),Z4801,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2163,Z5607,Z2163,Z2163⟩,⟨(R u113 Z2955 113),(R Z6340 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z606,Z4020,(R Z7273 u104 104),Z606⟩,⟨(R (R u90 Z1340 90) u92 92),Z4922,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2304,(R Z5844 u42 42),Z2304,Z2304⟩,⟨Z3124,(R Z6551 u98 98),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,Z6768,(R u1 Z45 1)⟩,⟨(R u15 Z759 15),(R Z4444 u42 42),(R Z7487 u116 116),(R u15 Z759 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5135,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2538 113),Z6088,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z275,Z3637,Z6984,Z275⟩,⟨(R u24 Z981 24),Z4700,Z7728,(R u24 Z981 24)⟩,⟨Z1978,Z5440,Z1978,Z1978⟩,⟨(R u102 Z2796 102),(R Z6221 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3830,Z7183,(R (R Z485 u26 26) u42 42)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4838,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2191,Z5707,Z2191,Z2191⟩,⟨Z3003,Z6444,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z645 79),Z4080,Z7292,(R u79 Z645 79)⟩,⟨Z1399,Z4964,Z1399,Z1399⟩,⟨Z2352,Z5864,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6580,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R Z6881 u116 116),(R u65 Z116 65)⟩,⟨(R u79 Z792 79),Z4512,(R Z7631 u116 116),(R u79 Z792 79)⟩,⟨Z1783,(R Z5177 u42 42),Z1783,Z1783⟩,⟨(R (R Z2593 u98 98) u116 116),Z6125,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3684,(R Z7034 u116 116),(R u79 Z328 79)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4739,(R Z7802 u104 104),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2029,Z5484,Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6248 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z512,Z3874,Z7222,Z512⟩,⟨(R u24 Z1202 24),Z4881,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2240,Z5743,Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R Z6476 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z689,Z4144,(R Z7343 u98 98),Z689⟩,⟨Z1470,Z5007,Z1470,Z1470⟩,⟨(R u102 Z2389 102),Z5964,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3211,Z6624,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3259 127),Z6684,(R u1 Z10 1)⟩,⟨Z721,(R Z4228 u42 42),(R Z7426 u92 92),Z721⟩,⟨Z1516,Z5047,Z1516,Z1516⟩,⟨Z2477,(R Z6018 u116 116),Z2477,Z2477⟩⟩,⟨⟨(R u100 Z182 100),Z3553,Z6916,(R u100 Z182 100)⟩,⟨Z935,Z4634,(R Z7673 u92 92),Z935⟩,⟨Z1885,Z5255,Z1885,Z1885⟩,⟨(R Z2671 u36 36),Z6174,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z401 u104 104),Z3733,(R (R Z7108 u92 92) u98 98),(R Z401 u104 104)⟩,⟨(R u22 Z1086 22),Z4767,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2113,Z5508,Z2113,Z2113⟩,⟨(R u49 Z2920 49),Z6306,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z581,Z3984,Z7246,Z581⟩,⟨(R u90 Z1321 90),Z4903,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u100 Z2283 100),Z5830,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3089,Z6528,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,Z6716,(R u65 Z32 65)⟩,⟨(R u79 Z746 79),Z4352,(R Z7452 u98 98),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6058,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z6966,(R u65 Z221 65)⟩,⟨Z969,(R Z4668 u42 42),(R (R Z7694 u98 98) u116 116),Z969⟩,⟨Z1923,Z5299,Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6203,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3771,(R Z7153 u104 104),(R u65 Z449 65)⟩,⟨Z1148,Z4808,Z1148,Z1148⟩,⟨Z2169,Z5650,Z2169,Z2169⟩,⟨Z2965,(R Z6404 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u92 92),Z4036,(R Z7277 u104 104),(R Z614 u92 92)⟩,⟨Z1349,Z4931,Z1349,Z1349⟩,⟨Z2318,(R Z5848 u42 42),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,Z6791,(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z4458,(R (R Z7575 u92 92) u116 116),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6096,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3644,(R Z6993 u98 98),(R u102 Z286 102)⟩,⟨Z985,Z4712,(R (R Z7734 u98 98) u104 104),Z985⟩,⟨Z1984,Z5446,Z1984,Z1984⟩,⟨(R u63 Z2815 63),Z6226,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3847,Z7191,(R u90 Z491 90)⟩,⟨(R u24 Z1190 24),Z4847,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2212,Z5729,Z2212,Z2212⟩,⟨(R u90 Z3007 90),(R Z6450 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4102,(R Z7304 u116 116),(R u79 Z656 79)⟩,⟨Z1403,Z4986,Z1403,Z1403⟩,⟨(R (R Z2370 u38 38) u42 42),Z5870,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3188,(R Z6592 u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6890,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4531,(R Z7639 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),Z5187,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6131 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3691,Z7042,(R u79 Z340 79)⟩,⟨Z1064,Z4745,(R Z7826 u104 104),Z1064⟩,⟨Z2050,(R Z5489 u42 42),Z2050,Z2050⟩,⟨Z2862,(R Z6256 u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R Z7229 u92 92),(R u15 Z531 15)⟩,⟨(R Z1257 u26 26),(R Z4885 u42 42),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2249,Z5747,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6488 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,Z4148,Z7351,Z694⟩,⟨Z1482,Z5011,Z1482,Z1482⟩,⟨Z2393,Z5978,Z2393,Z2393⟩,⟨Z3221,(R Z6636 u104 104),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3265 63),Z6696,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4242,(R (R Z7431 u92 92) u116 116),(R u15 Z727 15)⟩,⟨Z1530,Z5051,Z1530,Z1530⟩,⟨(R (R Z2501 u104 104) u128 128),Z6026,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R u100 Z186 100),Z3561,(R Z6929 u116 116),(R u100 Z186 100)⟩,⟨Z941,Z4640,(R Z7681 u92 92),Z941⟩,⟨(R Z1894 u38 38),Z5263,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6186 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3741,(R Z7116 u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4773,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2121,Z5596,Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R Z6312 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z587,Z4001,(R (R Z7254 u98 98) u116 116),Z587⟩,⟨(R u90 Z1331 90),Z4913,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2287,Z5835,Z2287,Z2287⟩,⟨Z3094,(R Z6535 u98 98),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z6748,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4360,(R Z7469 u104 104),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5097,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6064 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z6973 u92 92),(R u65 Z232 65)⟩,⟨Z973,Z4680,Z7710,Z973⟩,⟨(R u102 Z1970 102),Z5307,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u22 Z2768 22),Z6210,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z459,Z3794,(R Z7164 u116 116),Z459⟩,⟨Z1171,Z4812,Z1171,Z1171⟩,⟨Z2178,Z5660,Z2178,Z2178⟩,⟨(R (R Z2990 u26 26) u42 42),Z6416,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z618,Z4044,Z7283,Z618⟩,⟨Z1367,Z4935,Z1367,Z1367⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z6563 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,(R Z6829 u98 98),(R u1 Z90 1)⟩,⟨(R u15 Z768 15),Z4470,(R Z7592 u98 98),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6102,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z300,Z3651,(R Z7000 u98 98),Z300⟩,⟨(R u24 Z989 24),Z4721,(R (R Z7752 u98 98) u104 104),(R u24 Z989 24)⟩,⟨Z1996,Z5456,Z1996,Z1996⟩,⟨(R u63 Z2826 63),Z6231,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3860,(R Z7195 u104 104),(R u90 Z497 90)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4853,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2223,(R Z5734 u42 42),Z2223,Z2223⟩,⟨(R u90 Z3011 90),(R (R Z6456 u92 92) u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4110,(R Z7329 u116 116),(R u79 Z660 79)⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨Z2380,Z5918,Z2380,Z2380⟩,⟨Z3196,(R Z6604 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z6901,Z141⟩,⟨(R u113 (R u65 Z847 65) 113),Z4538,(R (R Z7647 u92 92) u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1800 100),Z5210,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),(R Z6144 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z353,Z3699,Z7051,Z353⟩,⟨(R Z1072 u86 86),Z4750,(R Z7832 u104 104),(R Z1072 u86 86)⟩,⟨(R Z2055 u36 36),(R Z5493 u42 42),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u24 Z2872 24),(R Z6268 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z545 79),Z3884,(R Z7233 u92 92),(R u79 Z545 79)⟩,⟨(R u90 Z1264 90),Z4890,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5751,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3068,(R Z6496 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z705,Z4172,(R Z7360 u98 98),Z705⟩,⟨Z1496,Z5034,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5986,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u128 128),Z6654,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),(R Z6704 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),Z4252,Z7439,(R u15 Z734 15)⟩,⟨(R u90 Z1538 90),Z5055,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3579,(R Z6936 u98 98),(R u1 Z199 1)⟩,⟨Z951,(R Z4653 u42 42),(R (R Z7686 u92 92) u116 116),Z951⟩,⟨(R u102 Z1900 102),Z5267,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2717 49),Z6191,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3759,Z7123,(R u1 Z415 1)⟩,⟨(R u22 Z1094 22),Z4781,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2131,Z5603,Z2131,Z2131⟩,⟨(R u113 Z2946 113),Z6330,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z591,Z4006,Z7267,Z591⟩,⟨(R (R u90 Z1335 90) u92 92),Z4917,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2300,(R Z5840 u42 42),Z2300,Z2300⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z6542 u98 98) u104 104),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z6757 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z754 79),Z4368,Z7481,(R u79 Z754 79)⟩,⟨(R u24 Z1623 24),Z5101,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z244,Z3620,(R Z6980 u92 92),Z244⟩,⟨(R u24 Z977 24),Z4692,Z7719,(R u24 Z977 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5431,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2787 102),Z6215,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z481 u42 42),Z3813,Z7173,(R Z481 u42 42)⟩,⟨(R Z1180 u88 88),Z4834,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2186 u98 98),(R Z5688 u42 42),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2997,Z6432,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z622 15),Z4056,(R Z7287 u116 116),(R u15 Z622 15)⟩,⟨(R Z1389 u92 92),Z4958,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z5858,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z6568 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R Z6846 u98 98),(R u1 Z101 1)⟩,⟨(R u79 Z788 79),Z4496,(R Z7616 u104 104),(R u79 Z788 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5173 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2551 49),Z6110,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3666,(R Z7021 u104 104),(R u15 Z314 15)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4733,(R Z7762 u98 98),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R Z2024 u104 104),Z5460,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3866,Z7200,(R u90 Z502 90)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4857,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2235,Z5739,Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R Z6472 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z678,Z4124,(R Z7338 u92 92),Z678⟩,⟨Z1452,Z5000,Z1452,Z1452⟩,⟨(R u102 Z2385 102),Z5956,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3200,Z6615,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z173,Z3500,Z6906,Z173⟩,⟨Z864,Z4546,(R Z7655 u92 92),Z864⟩,⟨(R u100 Z1853 100),Z5218,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2636 113),Z6156,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3716,Z7071,Z366⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4756,(R Z7847 u116 116),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2096,Z5499,Z2096,Z2096⟩,⟨Z2880,(R Z6282 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z556 79),(R Z3946 u42 42),(R Z7237 u92 92),(R u79 Z556 79)⟩,⟨(R u90 Z1271 90),Z4895,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2272,(R Z5819 u42 42),Z2272,Z2272⟩,⟨Z3075,Z6510,Z3075,Z3075⟩⟩,⟨⟨Z713,Z4184,Z7390,Z713⟩,⟨(R u22 Z1502 22),(R Z5039 u42 42),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z6668,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38119 ok38119)
