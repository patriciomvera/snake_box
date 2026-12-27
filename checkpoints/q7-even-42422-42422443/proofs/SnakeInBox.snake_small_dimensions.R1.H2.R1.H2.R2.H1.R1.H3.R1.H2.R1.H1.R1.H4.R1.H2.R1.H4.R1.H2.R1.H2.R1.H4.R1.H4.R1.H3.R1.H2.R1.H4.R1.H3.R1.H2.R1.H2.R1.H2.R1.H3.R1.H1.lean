import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s35637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8560054936911655288840) (lf 57349)) (node (lf 1269911) (lf 13087703104) (lf 8707908141265799938108) (lf 1269911)) (node (lf 57729259970569) (lf 8855401011470265925660) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 765688908842614796) (lf 8121032777) (lf 8121032777))) (node (node (lf 4899086345) (lf 3506479) (lf 6272640659568023879692) (lf 4899086345)) (node (lf 15772016811) (lf 1008923977362178134) (lf 15772016811) (lf 15772016811)) (node (lf 63228026183699) (lf 131953475846216) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 1004411579695415334) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3178845) (lf 1044916484390453268) (lf 1187857)) (node (lf 1098981675520925844) (lf 8265123208911926280208) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357961242) (lf 138546787188800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 1004410481660166204) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846089) (lf 89619861864464) (lf 8560181056392919564330) (lf 48932092846089)) (node (lf 139100906021045) (lf 138546787188760) (lf 139100906021045) (lf 139100906021045)) (node (lf 876647) (lf 9298240000213807661152) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 1062972121699680338) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3260685) (lf 8117396129536604045320) (lf 1597575)) (node (lf 4362346521) (lf 1080963977066709046) (lf 8707908145663846449220) (lf 4362346521)) (node (lf 15772278987) (lf 819750793988456494) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 76972190007308) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3375425) (lf 7305739392490930634764) (lf 5033517067)) (node (lf 25841409253391) (lf 1135039058432458864) (lf 25841409253391) (lf 25841409253391)) (node (lf 14161584277) (lf 1117015864970772576) (lf 14161584277) (lf 14161584277)) (node (lf 8255348851) (lf 1098969576328912934) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570207763) (lf 3211625) (lf 7453286337776762372134) (lf 5570207763)) (node (lf 1515577) (lf 1116978477548142616) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1117024657037197376) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 945863680263340100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 13086752792) (lf 846777890921480248) (lf 12550643867)) (node (lf 1564847) (lf 1117015860944044056) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 666607518017028104) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 1062970465587028060) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 565253) (lf 3424537) (lf 8560172030501967134728) (lf 565253)) (node (lf 30239724199943) (lf 13086818368) (lf 8560280153176907939914) (lf 30239724199943)) (node (lf 1810629) (lf 8265069182209072152622) (lf 1810629) (lf 1810629)) (node (lf 16175177963) (lf 1004406080929234964) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094170578948) (lf 3260743) (lf 1044912086343942156) (lf 1206980094170578948)) (node (lf 16107552912) (lf 8264843985735028801552) (lf 16107552912) (lf 16107552912)) (node (lf 65426915254343) (lf 1116992771199664182) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1099000916034355242) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243008891927830546) (lf 3309941) (lf 8707709970787567370278) (lf 1243008891927830546)) (node (lf 16644513974) (lf 119858847760408) (lf 16644513974) (lf 16644513974)) (node (lf 1843421) (lf 1117012562409111624) (lf 1843421) (lf 1843421)) (node (lf 1153058410315186360) (lf 1099000917779185732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280076) (lf 89620667170844) (lf 8117477220718175928376) (lf 85837127663781805736280076)) (node (lf 1459205866317692932) (lf 963869286773473308) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16443580645) (lf 882780298319224840) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 7453115184498247565320) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 990866690986934280) (lf 10134560903)) (node (lf 860199) (lf 138549404860480) (lf 860199) (lf 860199)) (node (lf 13893198023) (lf 1008908583192756282) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3539279) (lf 7231952420594004721684) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 963849490866372624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106505241) (lf 1135009369000837178) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104933028021) (lf 882806688410271800) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838675991) (lf 3383707) (lf 9003056034351061729318) (lf 5838675991)) (node (lf 138001260044443) (lf 1116994970222805016) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 9298140911126400680014) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 122609103208522) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615890572) (lf 819750800632234030) (lf 8117450201319434911804) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1080949679992602652) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1004423672310235144) (lf 16577798375) (lf 16577798375)) (node (lf 8658067553) (lf 6272640657369000624136) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 7231925392399170682888) (lf 90119)) (node (lf 1237135) (lf 117659825102934) (lf 8560181070686570725444) (lf 1237135)) (node (lf 12101532526851584983048) (lf 8855446047466539712540) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117024664621465828) (lf 1004403881369075724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79174032212100) (lf 3277107) (lf 7231871351402665394188) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1135024764781297750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 1080977172347093070) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200706664) (lf 945860936248999974) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 3318163) (lf 9003056024455457079316) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 9298275985030361579536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1080977167783411776) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880279) (lf 122608163684412) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252196339615170568) (lf 963859940119330832) (lf 8560280135584721895466) (lf 84628054252196339615170568)) (node (lf 12685058205) (lf 1080977167783411736) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 105012488036360) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 122610311200856) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597587) (lf 3408145) (lf 7231970428395444469768) (lf 1597587)) (node (lf 6510092321) (lf 102265520652346) (lf 8560199086184591867974) (lf 6510092321)) (node (lf 129207314800843) (lf 963865983540789294) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1044940126306500620) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3506497) (lf 8707691942095406694412) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 79169132363792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443482261) (lf 1135043457619820664) (lf 16443482261) (lf 16443482261)) (node (lf 7986896947) (lf 1004410480452206634) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 3342701) (lf 9002812839971183280166) (lf 12013707411)) (node (lf 3825655833) (lf 927837185984806936) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287716380) (lf 981897974504865864) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 113643749955257345633878072) (lf 122608700555332) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 117658683621400) (lf 9002857885863061717048) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1135043453861691416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1004393985495842824) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 1062977070374420584) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 8117459179931387346952) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 117660831105088) (lf 1062977062656868440) (lf 10847144912193109417990)) (node (lf 1810573) (lf 8855446057362144362542) (lf 1810573) (lf 1810573)) (node (lf 16175177957) (lf 891794096455729172) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 3490121) (lf 9003056020057410568204) (lf 1155211)) (node (lf 1378133375436873746) (lf 98965710700560) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103366625961301253300994070) (lf 8265123229802647207990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250681444) (lf 1004411580500721714) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339626131) (lf 3424633) (lf 8707745999584586399782) (lf 99516339626131)) (node (lf 67624059232307) (lf 138550545711128) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101304989) (lf 1135030259721961544) (lf 15101304989) (lf 15101304989)) (node (lf 8389615707) (lf 122608834773062) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186389) (lf 927831143905607708) (lf 990893079266000952) (lf 103914386186389)) (node (lf 1876165) (lf 1135006072613863452) (lf 1876165) (lf 1876165)) (node (lf 16443547845) (lf 891817738707189768) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 8559919828922833928200) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 8560280116893024223240) (lf 13355835527)) (node (lf 860217) (lf 117658683621448) (lf 860217) (lf 860217)) (node (lf 1974479) (lf 12080185408) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 3277139) (lf 7231970434992514236436) (lf 3154239495)) (node (lf 134702591025331) (lf 1116971880478670864) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526963769369) (lf 8855446063959214129210) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549813) (lf 1004418177973239864) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 3506559) (lf 7231952432688632627242) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 117653516058648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 70925010313305) (lf 8265123247394833252438) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727732019293) (lf 1044957722653294666) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778273) (lf 95668450951214) (lf 891816086218522684) (lf 778273)) (node (lf 963883583311200390) (lf 963856087936204828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 1062954524547579912) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 747672310840082440) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3408135) (lf 8560090965708674318344) (lf 1106053)) (node (lf 1826959) (lf 138550546030716) (lf 8117477227315245695044) (lf 1826959)) (node (lf 58829979639883) (lf 9298239962830412316700) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 1004410478438940684) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9664798852) (lf 3506487) (lf 8560036924712169029644) (lf 9664798852)) (node (lf 12684976269) (lf 1135026963804553306) (lf 12684976269) (lf 12684976269)) (node (lf 16309248211) (lf 1080981570393604182) (lf 16309248211) (lf 16309248211)) (node (lf 1974511) (lf 122606687289382) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 3473761) (lf 7231889380094826070054) (lf 9731940489)) (node (lf 101717107859607) (lf 837755296490422296) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1080981565829988416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 1062972120223285308) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378251) (lf 89620666875928) (lf 882803389405626418) (lf 1946378251)) (node (lf 1135011022429913244) (lf 1008923970718318616) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876131) (lf 122609640030271) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 129755190755416) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 846751502642413576) (lf 1409359877)) (node (lf 123156108116112) (lf 981886984287633466) (lf 1098987168514900038) (lf 123156108116112)) (node (lf 1941707) (lf 1135002771931004974) (lf 1941707) (lf 1941707)) (node (lf 68727060930661) (lf 1098983321835044876) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7305793435686459179020) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 1080943082922508304) (lf 11745452175) (lf 11745452175)) (node (lf 134155184259220) (lf 981884780365217846) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577896691) (lf 105014769680426) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3441009) (lf 8560118003799113007142) (lf 12013756563)) (node (lf 8120705081) (lf 1116988373152940056) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 1135020364117164104) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 1044942878508122180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 131952334995480) (lf 8560172056890246201400) (lf 1286173)) (node (lf 614467) (lf 7600842270470639566876) (lf 614467) (lf 614467)) (node (lf 860261) (lf 1004400582565707784) (lf 860261) (lf 860261)) (node (lf 1007727) (lf 1099008059235991647) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3359007) (lf 909801897425715208) (lf 1105927)) (node (lf 127005875298439) (lf 123156241842240) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906414733) (lf 100067638247478) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 945837291984273428) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187981) (lf 3244363) (lf 6936723450620822208532) (lf 1187981)) (node (lf 102816619602099) (lf 1008905282241953808) (lf 102816619602099) (lf 102816619602099)) (node (lf 999917328870719638) (lf 981886979388473402) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1675407238955417700) (lf 122607492595762) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312389) (lf 3187075) (lf 9002956955159259398182) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 927841584031383576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 8043744299713359953998) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 1062958370959122502) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682645) (lf 981891931620196380) (lf 8560280143281303289912) (lf 121506840682645)) (node (lf 56630687948871) (lf 837755297430192156) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986815079) (lf 909801897895477256) (lf 7986815079) (lf 7986815079)) (node (lf 2023615) (lf 6789068426640514777096) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 9003056017858387312648) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 131952334995528) (lf 32438747488267) (lf 32438747488267)) (node (lf 1974497) (lf 123157382692928) (lf 1974497) (lf 1974497)) (node (lf 16040911055) (lf 1004400584578973734) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3211609) (lf 882786896731209748) (lf 9731956871)) (node (lf 103916265447573) (lf 1008885487811231760) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 9298239979323086733370) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147507) (lf 122607895248952) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 95668450910254) (lf 8117396148228301717546) (lf 14429905047)) (node (lf 68723839311931) (lf 136347495432216) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 9150593984532266614870) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889492541) (lf 1099000918181838922) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 778263) (lf 1008901984982138926) (lf 8707773033276978577468) (lf 778263)) (node (lf 48933166964805) (lf 1116978477548503068) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1098953083654496264) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 9002758780282980319240) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 7305739390291907379208) (lf 1597573)) (node (lf 2214830097) (lf 107214598045750) (lf 1044942872669519940) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 98967724032046) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 945860934504169484) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3506491) (lf 6936741460621285212172) (lf 2885787659)) (node (lf 1941645) (lf 1117015865977405536) (lf 1941645) (lf 1941645)) (node (lf 14832787653) (lf 1080983769416859738) (lf 14832787653) (lf 14832787653)) (node (lf 17248952553) (lf 1044957720237375526) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 3162467) (lf 8707628905994274553894) (lf 1187977)) (node (lf 9076653869361651925158) (lf 963856087935844376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1135026961187029056) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 909834889686761540) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127819) (lf 100066497314840) (lf 7231970454783723536440) (lf 6107127819)) (node (lf 516151) (lf 1008926169741606936) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 860264503768612872) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 134148203995224) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 106501) (lf 3277077) (lf 9002857859474782650376) (lf 106501)) (node (lf 19596607492) (lf 1116994973108994106) (lf 9003056051943247773766) (lf 19596607492)) (node (lf 13624713357) (lf 1008901980485648430) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 1004393986301149204) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 891789697939456012) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 6862891436130552741904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1135007169977516086) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1044940128319766570) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 3539313) (lf 7305757421183091310630) (lf 15944596496403)) (node (lf 12416630964) (lf 12080119832) (lf 12416630964) (lf 12416630964)) (node (lf 14832853149) (lf 1117010363385823304) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284712) (lf 1062957271447494724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569869) (lf 783715955829489692) (lf 891813887195267128) (lf 51131384569869)) (node (lf 1663171) (lf 837768497206870044) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 6789032397843495747592) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 945830694444744712) (lf 4764917767)) (node (lf 1035927981061849222) (lf 131948912074816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 1116992775226589238) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 122605479329812) (lf 1957999) (lf 1957999))) (node (node (lf 1286285) (lf 3359055) (lf 9002758786880050085908) (lf 1286285)) (node (lf 133603213631667) (lf 837748699823554576) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348809) (lf 1135009369000771642) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549875) (lf 1062972119552196658) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 3416479) (lf 8560280133385698639910) (lf 1237015)) (node (lf 138001394393259) (lf 1116992771199516696) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 1116982328255512604) (lf 9003074058645175894072) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 85766739329052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 74773166751752) (lf 7449927719) (lf 7449927719)) (node (lf 9445859000902036996286) (lf 8117233999950018412552) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1140924421) (lf 3326251) (lf 7231790286609372577804) (lf 1140924421)) (node (lf 1342130966160039946) (lf 963883580894396494) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131956429406352) (lf 113261777895496) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 882810541465698342) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3440987) (lf 8560181044298291658772) (lf 11745222791)) (node (lf 846777897163571348) (lf 8043708236831480463376) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 67626206978123) (lf 119852807815232) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896983) (lf 1062972119954849848) (lf 7986896983) (lf 7986896983))) (node (node (lf 48930482233365) (lf 734172510832263184) (lf 8560136020396645777450) (lf 48930482233365)) (node (lf 1423205656265465914) (lf 119852807815192) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1153045214564941984) (lf 8855446081551400173658) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68726792364093) (lf 1004423677276291154) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 100067639058486) (lf 990895278289256508) (lf 1319063)) (node (lf 48933166964745) (lf 8265069172313467502620) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258185) (lf 1004384090159480844) (lf 7047258185) (lf 7047258185)) (node (lf 17249018081) (lf 7305676339897124077576) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 8707628889501600137224) (lf 90117)) (node (lf 1269903) (lf 12080930888) (lf 9003056046445689634876) (lf 1269903)) (node (lf 57730333745161) (lf 9150548916650155622428) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 801717705861644300) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 4899151881) (lf 3522863) (lf 6567788564747913576460) (lf 4899151881)) (node (lf 12550758539) (lf 1080981569252753494) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 136351522422856) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1657386792662171752) (lf 909832139229970470) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 3244381) (lf 1098959680724205588) (lf 10035172900632860393480)) (node (lf 1499191) (lf 9298140877041540218896) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 963883575726948416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 909830485197799484) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 79169334018064) (lf 909820589123387434) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 963883575726948376) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 9298276029010826690656) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 1099000918718709842) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8560117987306438590472) (lf 1204363)) (node (lf 6509830169) (lf 1116992774085738550) (lf 9003056050843736145988) (lf 6509830169)) (node (lf 13893197963) (lf 8264961095818015064110) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 122604942458892) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3408193) (lf 828739303156154380) (lf 9597722763)) (node (lf 61026049810471) (lf 1135043456478969976) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 1135030263480287328) (lf 16443400341) (lf 16443400341)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 3178861) (lf 7748434242956652068902) (lf 5570453523)) (node (lf 4362543159) (lf 1134992876326060056) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846489067610) (lf 1135039055815114816) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 113643749955258445950812216) (lf 1004418178778546244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 10939334680) (lf 8117414170323392626744) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 1135030259721961496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 1004384089891045384) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 1099000919389798492) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8707745983091911983112) (lf 9463472261)) (node (lf 56628540203047) (lf 113260637044800) (lf 8707908148962381332554) (lf 56628540203047)) (node (lf 1941701) (lf 9298086850338686091310) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 882810540257738772) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930116) (lf 3375433) (lf 1098955282677694476) (lf 1206980094371930116)) (node (lf 1466419) (lf 9297861653864642740240) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1135007169977581622) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 860288695843356722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243006692703223812) (lf 3342709) (lf 9002857875967457067046) (lf 1243006692703223812)) (node (lf 16644513972) (lf 123157382692888) (lf 16644513972) (lf 16644513972)) (node (lf 16980386013) (lf 1135026961187029064) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410180968632) (lf 1004413780866187334) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663780156267462668) (lf 85766403784732) (lf 8560199078488010473528) (lf 85837127663780156267462668)) (node (lf 11953940559313576148996) (lf 1008905283047260188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 882810539452432392) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 7748263089678137262088) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 1044909887320686600) (lf 11208302727)) (node (lf 7046897703) (lf 138546787147840) (lf 7046897703) (lf 7046897703)) (node (lf 16040714439) (lf 1080966177230815290) (lf 16040714439) (lf 16040714439)) (node (lf 7449960495) (lf 1044957719029415956) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3162451) (lf 828743701202665492) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 981863889644290064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 7896134307331279798330) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 1004410481391730744) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 3408255) (lf 9003074048749571244070) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 1135009369000722456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 8855446074954330406990) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 990902975072010314) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 837765199141748782) (lf 8560172059089269456956) (lf 270363)) (node (lf 118211393151111) (lf 1116978477548437532) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1044940126038065160) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 6789149491433807593480) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 7305712368694143107080) (lf 155655)) (node (lf 1564823) (lf 117660831875158) (lf 8707755023276515573828) (lf 1564823)) (node (lf 12101532535098123534344) (lf 9150593952646429409308) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117024664621465828) (lf 846753702135431180) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79174032212100) (lf 3309875) (lf 7453232280287582666764) (lf 79174032212100)) (node (lf 1548459) (lf 1135024766928781398) (lf 1548459) (lf 1548459)) (node (lf 14698602707) (lf 1117005969366122574) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 1004418176765280294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784712) (lf 3375457) (lf 6567806593440074252326) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 783712100156669976) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1117005965339246656) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 990895278490615868) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210760) (lf 1008895936393117712) (lf 6936804531906789441586) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 1117005965339246616) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 105012756471820) (lf 1925349) (lf 1925349)) (node (lf 139105067049149) (lf 127556167467096) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7305757404690416893960) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 107214866481210) (lf 990900775847395398) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1008901980485582894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1044912086343999500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3522881) (lf 9002839847275296391180) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 79169669234704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443285653) (lf 837769590544482358) (lf 16443285653) (lf 16443285653)) (node (lf 8255332435) (lf 1004411579963850794) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161191059) (lf 3285391) (lf 6936804525309719674918) (lf 14161191059)) (node (lf 8120639543) (lf 963865983540641816) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846489067548) (lf 1008919572671742024) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 136905775554793) (lf 990899682979577924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 117660831105048) (lf 7305793459875714990136) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 810743600907665436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 765686709819359240) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 1099005865245966440) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 8560181037701221892104) (lf 13221601413)) (node (lf 100617059360903) (lf 119857706909760) (lf 1099005860212703320) (lf 100617059360903)) (node (lf 1941645) (lf 9150593962542034059310) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 1004411578487455764) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940485) (lf 3539273) (lf 6272640663966070390804) (lf 9731940485)) (node (lf 1378164162030911539) (lf 98965710766096) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 103367511432038939215151126) (lf 8855446061760190873654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681444) (lf 1004413779524010034) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 3449251) (lf 9002893904764476096550) (lf 10537312403)) (node (lf 67624059232299) (lf 837769590141796376) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218653) (lf 1117024657037197384) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 963859940924637212) (lf 1044936275599753272) (lf 121506572230805)) (node (lf 1613957) (lf 6863008536317934354460) (lf 1613957) (lf 1613957)) (node (lf 1099008067021611204) (lf 891787499385962504) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056383) (lf 8707493781512778776584) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3375401) (lf 8707854069482969071624) (lf 11208417415)) (node (lf 860169) (lf 117660831105096) (lf 860169) (lf 860169)) (node (lf 1695889) (lf 113261777895488) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 3342675) (lf 846758099712180244) (lf 5301723143)) (node (lf 103915996995733) (lf 1134986279256588304) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426767385) (lf 9150593969139103825978) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547829) (lf 101160975851576) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 3539327) (lf 7305739408983605051434) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 119852807749656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800609) (lf 9150566962934502342742) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727732019261) (lf 1062960569982378058) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221207) (lf 927837191689322542) (lf 8560181066288524214332) (lf 221207)) (node (lf 1035941177349128326) (lf 981870486714122268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 1062924286098661384) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 8117315064743311228936) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3457287) (lf 8707664918298619166728) (lf 1138821)) (node (lf 8191210140627507527822) (lf 138550545711171) (lf 8560199085085080240196) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 9298275991627431346204) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355549880548) (lf 891789698409218060) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1138699) (lf 3522871) (lf 8707610877302113878028) (lf 1138699)) (node (lf 15906349227) (lf 1135026965952036954) (lf 15906349227) (lf 15906349227)) (node (lf 14698569875) (lf 1117010367412633686) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 990896932522786854) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3490145) (lf 7453250308979743342630) (lf 9731940489)) (node (lf 135802102669479) (lf 85766202163224) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1135024762163740736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 1099000917242314812) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 95668450738200) (lf 8117450195821876772914) (lf 3959660571)) (node (lf 1564735) (lf 1080981565829988376) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 14965997631) (lf 1925351) (lf 1925351)) (node (lf 141304224653501) (lf 129749620613208) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 73733) (lf 3178773) (lf 8117414143935113560072) (lf 73733)) (node (lf 1368227) (lf 1008908582051905594) (lf 8560280150977884684358) (lf 1368227)) (node (lf 1663117) (lf 927837185985019950) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 1098955282677751820) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3227973) (lf 882782498684698636) (lf 1155085)) (node (lf 16040452267) (lf 1116971880478343184) (lf 16040452267) (lf 16040452267)) (node (lf 134154513055892) (lf 1008906378532094006) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846332147) (lf 122606955724842) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3457393) (lf 8707691956389057855526) (lf 14161240211)) (node (lf 66524816023577) (lf 1135002771930857496) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 981902372551442504) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283577) (lf 1044942872669577284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 136350381572120) (lf 8707746009480191049784) (lf 33537050976269)) (node (lf 680003) (lf 7895990175650529263644) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 828737102455177224) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 1099008066416705644) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 8117477194329896861704) (lf 2617319431)) (node (lf 819750800901554310) (lf 123151745310784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970471896088716) (lf 100067638313014) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 1004418175557320724) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3260747) (lf 8117315071340380995604) (lf 10537246853)) (node (lf 100617462112403) (lf 1080962876280012816) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951382) (lf 1008908577555349562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1675407239156768868) (lf 1004423675128807474) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12147990677) (lf 3219847) (lf 990883183661350950) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 981884780365135896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 8265105228598277226574) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 1062972120894373958) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 1008895937198424092) (lf 8707854095871248138296) (lf 103914386137229)) (node (lf 47834057990151) (lf 8264979100320919928860) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 1004413776705437704) (lf 7047274567) (lf 7047274567)) (node (lf 1958111) (lf 6936642379230459625480) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3244331) (lf 9003074032256896827400) (lf 1122313)) (node (lf 58827831894059) (lf 136350381572168) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843345) (lf 131953475846208) (lf 1843345) (lf 1843345)) (node (lf 16040911023) (lf 860288695038050342) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3277145) (lf 8117450179329202356244) (lf 13892722831)) (node (lf 134702859493557) (lf 1080943082922901520) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 1004423675531460664) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 10939293760) (lf 8560118005998136262698) (lf 13745439023113)) (node (lf 68723570860061) (lf 138546787123224) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 9298167937122211463254) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 115461539430482) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778255) (lf 1080959579020197934) (lf 9002920938456868274236) (lf 778255)) (node (lf 57729259987013) (lf 1134992876326420508) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1099000913752653832) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 6789167505832317108232) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 7453313342881852227592) (lf 1138823)) (node (lf 4362346525) (lf 100066497462326) (lf 1062957271447437380) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 927840490962403374) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 945832893937762316) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3522875) (lf 7453250294686092181516) (lf 5033271307)) (node (lf 15906349197) (lf 1135030262339436640) (lf 15906349197) (lf 15906349197)) (node (lf 16443482323) (lf 1117012566435889242) (lf 16443482323) (lf 16443482323)) (node (lf 1974505) (lf 1062954526560845862) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 3309923) (lf 9002776811174164250662) (lf 1319057)) (node (lf 9076653869361651925142) (lf 981870486713761816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1080987063388209216) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 909834883244310596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 107214597963800) (lf 7305757431078695960632) (lf 6107389979)) (node (lf 516143) (lf 1117012562409111576) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 630578720997998600) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 134155384815704) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 7305793433487435923464) (lf 4630618117)) (node (lf 1368103) (lf 1135009371618508858) (lf 990902974870650954) (lf 1368103)) (node (lf 15906611403) (lf 1080959575597318190) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441399517284) (lf 1004396185324437524) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887580933094851559428) (lf 3162439) (lf 8560181039900245147660) (lf 9887580933094851559428)) (node (lf 1433745) (lf 702640711002193936) (lf 1433745) (lf 1433745)) (node (lf 48934106587207) (lf 927841584031531062) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 1062942977796333610) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 3178869) (lf 7453331373773036159014) (lf 15944596496389)) (node (lf 136351858475188) (lf 12080185368) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353243) (lf 1135024762163740744) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 1062972120760156228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 98966986522652) (lf 8117459206319666413624) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 98966516006940) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 846751500964691976) (lf 958565) (lf 958565)) (node (lf 2105595) (lf 6936606350433440595976) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 8117513223126915891208) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 131954482479168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 1135007173736103990) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211051) (lf 990873288258060308) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3440975) (lf 6789167512429386874900) (lf 1171471)) (node (lf 6863008549520194945170) (lf 9297996761853464100880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 981886979388538938) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662517) (lf 1099000916571226162) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910035) (lf 3506557) (lf 8707854085975643488294) (lf 1677910035)) (node (lf 102816351084699) (lf 1135007169977434136) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 8265123242996786741326) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 1134996726765027356) (lf 7305793462074738245692) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 927827290380304412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 122604674023432) (lf 6912794663) (lf 6912794663)) (node (lf 2105473) (lf 8559955857719852957704) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4899020805) (lf 3359023) (lf 666609716570521612) (lf 4899020805)) (node (lf 1342130966965346314) (lf 1080977171206242382) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1728595) (lf 117659824472136) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 882796792805621798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3473755) (lf 8560199058696801173524) (lf 13892706439)) (node (lf 1098981675520925874) (lf 8265069165716397735952) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398212635) (lf 123151745351744) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896951) (lf 1098983324787834936) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 783715955024183312) (lf 7305793452179133595690) (lf 31337759285257)) (node (lf 1423205656265465884) (lf 123151745351704) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 843877) (lf 9150593986731289870426) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 1044950575089516626) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319055) (lf 102266662314042) (lf 1044938474623008828) (lf 1319055)) (node (lf 57729259986953) (lf 9298086840443081441308) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 860278797688422412) (lf 66528037642313) (lf 66528037642313)) (node (lf 1157563659344281824) (lf 7453250292487068925960) (lf 1157563659344281824) (lf 1157563659344281824)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 6789203534629336137736) (lf 155653)) (node (lf 1564827) (lf 13087703112) (lf 891820484265033796) (lf 1564827)) (node (lf 12101532535098123534404) (lf 9298122869240100470812) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803303) (lf 860288693293219852) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79791760533807327459983364) (lf 3162419) (lf 6789149493632830849036) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 1117010366271782998) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 138550545711176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657395039200723052) (lf 909818390569893926) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3277149) (lf 8707854076080038838292) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 9150593946049359642640) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 981897974504865856) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 1004413780195098684) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054144109948558278664) (lf 107212047908880) (lf 8560199070791429079082) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 981897974504865816) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 120959097602136) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3326221) (lf 8707691939896383438856) (lf 1335435)) (node (lf 4362346513) (lf 1116999922186387510) (lf 9003074065242245660740) (lf 4362346513)) (node (lf 15772377291) (lf 837765192497971246) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 990868890211549196) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3440961) (lf 8117396131735627300876) (lf 11476770955)) (node (lf 61026049810447) (lf 702640708586242064) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443482309) (lf 1117024661063794800) (lf 16443482309) (lf 16443482309)) (node (lf 7852679219) (lf 882810541734133802) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 3244397) (lf 8117369124431514189862) (lf 10134659219)) (node (lf 35737953558553) (lf 95661806960664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567305453124927516) (lf 1135043453861691456) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 113643491687329514818043960) (lf 107764958036036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 13086818328) (lf 8560136028093227171896) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 1117024657037197336) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1597603) (lf 860278797419986952) (lf 1597603) (lf 1597603)) (node (lf 9445872510601273245884) (lf 1062977068226936936) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 9002893888271801679880) (lf 10000343173)) (node (lf 56628003266567) (lf 113262784528448) (lf 1044956066809086040) (lf 56628003266567)) (node (lf 1613965) (lf 8265105211006091182126) (lf 1613965) (lf 1613965)) (node (lf 16980484331) (lf 882786897200971796) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 3424585) (lf 8560280119092047478796) (lf 9731940491)) (node (lf 32439284424723) (lf 783705504295010320) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426781003847) (lf 8043708257722201391158) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 882810542271004722) (lf 2007157) (lf 2007157))) (node (node (lf 1243008891726479364) (lf 3252619) (lf 8117450189224807006246) (lf 1243008891726479364)) (node (lf 1531963) (lf 131953475846168) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1080987063388209224) (lf 15101304989) (lf 15101304989)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 107212853215260) (lf 9002920936257845018680) (lf 85837127663781805736230924)) (node (lf 11953940559313576148996) (lf 1080962877085319196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 882780300131205128) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 630578720528236552) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1062924286098604040) (lf 13355786375)) (node (lf 7046750217) (lf 138551552344128) (lf 7046750217) (lf 7046750217)) (node (lf 8781650092016033906830) (lf 1116994974249844794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1062930883168428052) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239499) (lf 3195219) (lf 8560117993903508357140) (lf 3154239499)) (node (lf 103916265447603) (lf 1008885487811166224) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769417) (lf 8265105217603160948794) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 1004411580903374904) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659591) (lf 3441023) (lf 7453286339975785627690) (lf 5838659591)) (node (lf 9224227824150620029098) (lf 4832362520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 9150593980134220103758) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 1004423676739420234) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270359) (lf 95668450885678) (lf 8707746011679214305340) (lf 270359)) (node (lf 127008023044231) (lf 1134992876326354972) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1044909887320743944) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 6936723444023752441864) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 801715506368626696) (lf 155659)) (node (lf 1826967) (lf 123157383241824) (lf 9002902928456405270596) (lf 1826967)) (node (lf 12101532535098123517960) (lf 9298167905236374257692) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131957033582820) (lf 882810539720867852) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9195012228) (lf 3424567) (lf 747674509863337996) (lf 9195012228)) (node (lf 1400973) (lf 1008926174237950042) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 1135020367875637326) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 105014501244966) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 3408225) (lf 6789167522324991524902) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 98966515712024) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1135020364117164096) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 1044957721713770556) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107194376) (lf 1116982327450206224) (lf 828760193877082162) (lf 84628054252200188107194376)) (node (lf 139100905971869) (lf 1135020364117164056) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990885) (lf 122606687084582) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 127550328922200) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3457297) (lf 7453331357280361742344) (lf 1089541)) (node (lf 15100813469) (lf 102265520717882) (lf 1044943972181147718) (lf 15100813469)) (node (lf 1663173) (lf 1080959575597252654) (lf 1663173) (lf 1663173)) (node (lf 1941613) (lf 1044957718492545036) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3547567) (lf 846753701665669132) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 927820693310210064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134155184259268) (lf 9297996782744185028662) (lf 134155184259268) (lf 134155184259268)) (node (lf 8255332403) (lf 1004413778987139114) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 3375473) (lf 7231952430489609371686) (lf 12013723795)) (node (lf 66524279136281) (lf 1008901980485435416) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 1080977167783411784) (lf 15101305051) (lf 15101305051)) (node (lf 136905775554745) (lf 990899676537126980) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 123156241842200) (lf 882806687940509752) (lf 14698373275)) (node (lf 565315) (lf 6862972507520915324956) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1004396184519131144) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 1099005860212703327) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 8707754990291166740488) (lf 13221666949)) (node (lf 127005875364007) (lf 119852807774272) (lf 9003056064037875679324) (lf 127005875364007)) (node (lf 15906611397) (lf 9298167915131978907694) (lf 15906611397) (lf 15906611397)) (node (lf 16980517101) (lf 909808494965243924) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3162443) (lf 6567788569145960087572) (lf 10537279629)) (node (lf 1378164161762451474) (lf 963869285968166928) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 103367511432038939215052822) (lf 102259413745722) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675407239156768882) (lf 1004418177570586674) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12147925139) (lf 3506553) (lf 8707773021182350671910) (lf 12147925139)) (node (lf 32439015923739) (lf 100059853537304) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072797) (lf 1135039055815114824) (lf 2072797) (lf 2072797)) (node (lf 8255135803) (lf 1044943978019749958) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 1062950674377670712) (lf 88521223348365)) (node (lf 1630279) (lf 819740898383806492) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1004411577682149384) (lf 1892455) (lf 1892455)) (node (lf 2023663) (lf 9002641686692668473352) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 9003001974662858768392) (lf 13355901063)) (node (lf 1333122668064718856) (lf 123156241842248) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16175079631) (lf 117659824472128) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 1004396186532397094) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3359063) (lf 8560136008302017871892) (lf 5301985295)) (node (lf 134702859460787) (lf 963849490866438160) (lf 134702859460787) (lf 134702859460787)) (node (lf 12691900407449987498056) (lf 9298167921729048674362) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513076) (lf 105015709204536) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159239) (lf 89619861889040) (lf 7453313361573549899818) (lf 12282159239)) (node (lf 1548349) (lf 123151745286168) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695256) (lf 9298140915524447191126) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889558109) (lf 1062972121162809418) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 221199) (lf 963865988708352046) (lf 9002902924058358759484) (lf 221199)) (node (lf 1035945575395639430) (lf 1008892084880998428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1062972116733624328) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 8560036922513145774088) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 6936804508817045258248) (lf 1204357)) (node (lf 1318945) (lf 837769597188259894) (lf 8117513256112264724548) (lf 1318945)) (node (lf 12175328519692063694914) (lf 819754099905314862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 1004411577950584844) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3359035) (lf 9002758782482003574796) (lf 1006739467)) (node (lf 1548429) (lf 1080987066810892384) (lf 1548429) (lf 1548429)) (node (lf 133605361377491) (lf 1135024765922148438) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 1004423674323501094) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 3514795) (lf 8117333095634495160358) (lf 1187981)) (node (lf 100617327796375) (lf 85766739034136) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1008926169741606976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440393785) (lf 891820484734795844) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107144219) (lf 12080930840) (lf 891810588660383794) (lf 6107144219)) (node (lf 532543) (lf 1117010363385823256) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 127558314950719) (lf 1990887) (lf 1990887)) (node (lf 141304224522429) (lf 129757338239064) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 8560136001704948105224) (lf 4630585349)) (node (lf 1400995) (lf 1008913531397734458) (lf 9003002008747719229510) (lf 1400995)) (node (lf 14832722117) (lf 963865983540854830) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 1099000914021089292) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3260741) (lf 8117450174931155845132) (lf 15944059559947)) (node (lf 11745419407) (lf 1134986279256260624) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269451923604) (lf 1080963973643763766) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662547) (lf 990885382885965866) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 3482023) (lf 9002839861568947552294) (lf 14161436819)) (node (lf 8120639513) (lf 100067638165528) (lf 8120639513) (lf 8120639513)) (node (lf 1810651) (lf 1008923970718318664) (lf 1810651) (lf 1810651)) (node (lf 136905641238713) (lf 1044957722250641476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237020685) (lf 136352529055768) (lf 9002893914660080746552) (lf 51129237020685)) (node (lf 1614019) (lf 9297942725255005323292) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 860288693024784392) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 5460866824533992112136) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 8560199052099731406856) (lf 4764803079)) (node (lf 1035927981531652258) (lf 123158389325888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 963870387895713846) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 105013293285396) (lf 1941733) (lf 1941733))) (node (node (lf 10537246853) (lf 3293515) (lf 8560036929110215540756) (lf 10537246853)) (node (lf 102816485367955) (lf 1116991673299042320) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553853078) (lf 1080966172667019322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 1044957721042681906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925125) (lf 3375485) (lf 1044926379995103270) (lf 12147925125)) (node (lf 103916399648923) (lf 1008906378532012056) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 8855401038958056620110) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 1098987168514957382) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 1008913529384468508) (lf 9003002001051137835064) (lf 121508719730837)) (node (lf 56630687883271) (lf 8855274910680699322396) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 945860934235734024) (lf 7047274535) (lf 7047274535)) (node (lf 1958079) (lf 7231790284410349322248) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1140924423) (lf 3260715) (lf 6124985642184786214924) (lf 1140924423)) (node (lf 1342104577880973322) (lf 136352529055816) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1974417) (lf 136351522422848) (lf 1974417) (lf 1974417)) (node (lf 16040714415) (lf 1004403883113906214) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3359067) (lf 8560172037099036901396) (lf 11745222795)) (node (lf 134702591025301) (lf 1134986279256653840) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 113254932742208) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 1044940129259290680) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 123156241842243) (lf 9002839863767970807850) (lf 31337759301653)) (node (lf 68723839311901) (lf 113254932742168) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450662432) (lf 9150666042126304673878) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366077) (lf 122609640079442) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 1116988376039227438) (lf 8560235109484052758588) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 7896134290838605381660) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 860268902083624972) (lf 7584161895) (lf 7584161895)) (node (lf 17249050849) (lf 6936741458422261956616) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 7748461248061741924360) (lf 1204359)) (node (lf 6509830173) (lf 981884785264377910) (lf 1098986069003272260) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1116991675312308270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3277117) (lf 6936777489418304241676) (lf 2885804043)) (node (lf 129754989936780) (lf 1135030264486920288) (lf 129754989936780) (lf 129754989936780)) (node (lf 14832787605) (lf 1135026964945403994) (lf 14832787605) (lf 14832787605)) (node (lf 2105585) (lf 1062972118746890278) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 3342691) (lf 6936777503711955402790) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1008892084880637976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 1117015860944044096) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 1004413780731969604) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361555) (lf 10939269144) (lf 7453331383668640809016) (lf 10537361555)) (node (lf 1564859) (lf 1135026961187029016) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004379691844468744) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 1044956072647655516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 172037) (lf 3326229) (lf 882780299661443080) (lf 172037)) (node (lf 3691372583) (lf 10939334720) (lf 1044946171204403274) (lf 3691372583)) (node (lf 14832722061) (lf 1116988373153153070) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441600868452) (lf 801722103908155412) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206973497100812292) (lf 3211591) (lf 8560199054298754662412) (lf 1206973497100812292)) (node (lf 1974447) (lf 702640711539064848) (lf 1974447) (lf 1974447)) (node (lf 65426915254355) (lf 1008906378532159542) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315731) (lf 1062972119015325738) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 3228021) (lf 8117414160427787976742) (lf 10182728842672787832836)) (node (lf 136351858475188) (lf 113261777895448) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 1008926169741606984) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284664) (lf 1098986074036666436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127537679366701088780) (lf 819744752848519196) (lf 8560181064089500958776) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 98966516072476) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 860290892048072712) (lf 827461) (lf 827461)) (node (lf 2105591) (lf 7231754255613330292744) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79187223900077411688054791) (lf 3195173) (lf 8560235080896750436360) (lf 79187223900077411688054791)) (node (lf 466983) (lf 136350381572160) (lf 466983) (lf 466983)) (node (lf 12322920488879339945998) (lf 102266661503034) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 1004423673115541524) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3457359) (lf 8707628896098669903892) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 79169669562384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287348761) (lf 1008908577555415098) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104933028069) (lf 860290895269298232) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 3539325) (lf 9003001991155533185062) (lf 1677910023)) (node (lf 138001260109995) (lf 102258876825624) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 8855419053356566134862) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 111063492919370) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 1135014318951071772) (lf 7748515319844572790844) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 981870486714056732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118569510) (lf 990866690986729480) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658067577) (lf 8707529810309797806088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677860873) (lf 3440943) (lf 8117234002149041668108) (lf 1677860873)) (node (lf 12550791339) (lf 1135020366734786638) (lf 12550791339) (lf 12550791339)) (node (lf 63228026216531) (lf 119858847760456) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 1004410480183771174) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3490139) (lf 8707773011286746021908) (lf 13892968591)) (node (lf 1098979476296319124) (lf 8265105194513416765456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961290) (lf 131948912115776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798647) (lf 882810542942093372) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 819744752043212816) (lf 8117450191423830261802) (lf 48929945329673)) (node (lf 12685107381) (lf 131948912115736) (lf 12685107381) (lf 12685107381)) (node (lf 876645) (lf 9298239996915272777818) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 1044957723190165586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564833) (lf 12080930880) (lf 1098981670956761148) (lf 1564833)) (node (lf 57730333745221) (lf 8043744272225569259548) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121098345) (lf 747674510333100044) (lf 8121098345) (lf 8121098345)) (node (lf 3162371) (lf 765686709349597192) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 6936777487219280986120) (lf 548869)) (node (lf 1826971) (lf 113261778591822) (lf 8117459212916736180292) (lf 1826971)) (node (lf 12101460469257547055112) (lf 8855419025868775440412) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803301) (lf 828739303625916428) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79174032212100) (lf 3227955) (lf 6936723446222775697420) (lf 79174032212100)) (node (lf 129204361715851) (lf 1117010368419266646) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469747699730) (lf 1008919578309034062) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657395039200723048) (lf 1004413778718703654) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224988445433233416) (lf 3342685) (lf 8707908119275567382548) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 9298167898639304491024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 1008919572671742016) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 105015977639996) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210772) (lf 89619861930000) (lf 9002920928561263624234) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 1008919572671741976) (lf 139100906021021) (lf 139100906021021)) (node (lf 13060808272824844976194) (lf 122604673818632) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139105067245789) (lf 120952655151192) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3375377) (lf 9002839845076273135624) (lf 1335443)) (node (lf 6509830161) (lf 1135007172595253302) (lf 909835982286176326) (lf 6509830161)) (node (lf 14698504331) (lf 95662343979054) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 1004423672578670604) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3473729) (lf 8560117989505461846028) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 98965710372880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832672917) (lf 1135039059573309552) (lf 14832672917) (lf 14832672917)) (node (lf 7986896979) (lf 882798991828877354) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 3309933) (lf 8707664934791293583398) (lf 10403094675)) (node (lf 66524816023607) (lf 95662343831576) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861148) (lf 963883575726948424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445145505848) (lf 107758515585092) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 113260637044760) (lf 8707709980683172020280) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1135039055815114776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 747672311309844488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056891) (lf 1062977062656868447) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 891787498916200456) (lf 13221568645)) (node (lf 56628540137479) (lf 117658683621440) (lf 1062970465587003480) (lf 56628540137479)) (node (lf 1941725) (lf 8265123225404600696878) (lf 1941725) (lf 1941725)) (node (lf 1941739) (lf 1004410478975811604) (lf 1941739) (lf 1941739))) (node (node (lf 10537246859) (lf 3457353) (lf 8707908114877520871436) (lf 10537246859)) (node (lf 63225878470707) (lf 837768496401563664) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834326425623) (lf 8265069186607118663734) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 1004410480989077554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891927830532) (lf 3375481) (lf 8560172046994641551398) (lf 1243008891927830532)) (node (lf 33539064487979) (lf 136351522422808) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 1117015860944044104) (lf 16980386013) (lf 16980386013)) (node (lf 8389615731) (lf 108858027212870) (lf 8389615731) (lf 8389615731))) (node (node (lf 86322065875085) (lf 89620667236380) (lf 945857082723811384) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 1116991674104348700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 1004410478170505224) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 8117197971152999383048) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 1098953083654438920) (lf 11208351879)) (node (lf 466953) (lf 113260637044808) (lf 466953) (lf 466953)) (node (lf 1843407) (lf 1135009372759359546) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 1062972117538930708) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3227987) (lf 8707691946493453205524) (lf 5301723147)) (node (lf 101716973740181) (lf 1080943082922835984) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287234073) (lf 8265123232001670463546) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549861) (lf 1004413779926663224) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 3473791) (lf 8117369126630537445418) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 113254932676632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 9298167932724164952142) (lf 1843297) (lf 1843297)) (node (lf 68727732084829) (lf 1044946177043005514) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270351) (lf 107214061174830) (lf 9002893916859104002108) (lf 270351)) (node (lf 1035945575865442498) (lf 927827290380369948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1044957718224109576) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 7231871349203642138632) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 9518817189505810874372) (lf 3326211) (lf 8117369107938839773192) (lf 9518817189505810874372)) (node (lf 1564815) (lf 123158390014048) (lf 909834882774548548) (lf 1564815)) (node (lf 1663051) (lf 9150666010240467468316) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 882782499154460684) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9664798854) (lf 3473719) (lf 8117315066942334484492) (lf 9664798854)) (node (lf 1941675) (lf 1008926176385433690) (lf 1941675) (lf 1941675)) (node (lf 14430134419) (lf 1008923976355545174) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 91265841168422) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3440993) (lf 6936741474914936373286) (lf 1187983)) (node (lf 135802102669491) (lf 819740897712504856) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1008923970718318656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 1062952873400983612) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1134996725959720976) (lf 8560136024794692288562) (lf 1269787)) (node (lf 16980091037) (lf 981902372551442456) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 105014501302310) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 127558314950744) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 872488965) (lf 3490065) (lf 7748479262460251439112) (lf 872488965)) (node (lf 15100813457) (lf 927843788759089210) (lf 1062958370959065158) (lf 15100813457)) (node (lf 1810635) (lf 1116988373153087534) (lf 1810635) (lf 1810635)) (node (lf 68727060930667) (lf 1062926485121916940) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3178821) (lf 8560136003903971360780) (lf 13624500363)) (node (lf 11745452199) (lf 1008885487810838544) (lf 11745452199) (lf 11745452199)) (node (lf 120960373522580) (lf 100060390490166) (lf 120960373522580) (lf 120960373522580)) (node (lf 7718199347) (lf 1004418177033715754) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 3408241) (lf 828753596807315494) (lf 14161207443)) (node (lf 4362543129) (lf 1080959575597105176) (lf 4362543129) (lf 4362543129)) (node (lf 15101305051) (lf 1117005965339246664) (lf 15101305051) (lf 15101305051)) (node (lf 136905775456441) (lf 1004423676336767044) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 123158389325848) (lf 8117450199120411656248) (lf 8043618171440365453450)) (node (lf 581699) (lf 783712101364776988) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 860285394489851912) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 1099005867393450088) (lf 1007735) (lf 1007735)))) (node (node (node (lf 882786900221427845) (lf 3522845) (lf 9002902895471056437256) (lf 882786900221427845)) (node (lf 127005338427527) (lf 119859854393408) (lf 9003074085033454960744) (lf 127005338427527)) (node (lf 14832672909) (lf 837769598329110582) (lf 14832672909) (lf 14832672909)) (node (lf 1974509) (lf 1004413777510744084) (lf 1974509) (lf 1974509))) (node (node (lf 10537279629) (lf 3195211) (lf 6789149498030877360148) (lf 10537279629)) (node (lf 1378164162030886930) (lf 981883684477681680) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1108007568553951430) (lf 927843783054721082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1675405039932162148) (lf 105015306551346) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 99516339626117) (lf 3539321) (lf 9002920926362240368678) (lf 99516339626117)) (node (lf 67623924949035) (lf 100060390408216) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810589) (lf 1135043453861691464) (lf 1810589) (lf 1810589)) (node (lf 16980599027) (lf 1044957722384859206) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 981874339434151964) (lf 1098979471933505592) (lf 103914654638229)) (node (lf 47834058006599) (lf 837755296893321244) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 909832137216704520) (lf 7449944167) (lf 7449944167)) (node (lf 2023647) (lf 6124985639985762959368) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 8707908112678497615880) (lf 13356032135)) (node (lf 1400875) (lf 123158389325896) (lf 1400875) (lf 1400875)) (node (lf 15101190289) (lf 119858847760448) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 860285396503117862) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3424599) (lf 7305793440084505690132) (lf 9731956875)) (node (lf 134702322573461) (lf 981863889644355600) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691792317210438467608) (lf 9150666026733141884986) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 101161445818424) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 89620667195420) (lf 828755795830571050) (lf 14429642887)) (node (lf 35738222026781) (lf 131948912050200) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600517664) (lf 8855446079352376918102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 70926889492573) (lf 1098989367538212938) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 188431) (lf 981880387217866798) (lf 8560199080687033729084) (lf 188431)) (node (lf 8486466157489704943750) (lf 1080949679992668188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1098983321566609416) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 8707610875103090622472) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 7231952413996934955016) (lf 1335429)) (node (lf 2214830105) (lf 100066497396790) (lf 990899676335767620) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 98967723966510) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 909804096918732812) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812045835) (lf 3391803) (lf 6789167508031340363788) (lf 1812045835)) (node (lf 1941693) (lf 1117015863829921888) (lf 1941693) (lf 1941693)) (node (lf 8929206034056095482002) (lf 1008926175378800730) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974509) (lf 1044940128051331110) (lf 1974509) (lf 1974509))) (node (node (lf 10805715081) (lf 3539297) (lf 8560054953404329705510) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 927827290380009496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1080983764853276736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077785) (lf 1004411581708681284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107127827) (lf 13087703064) (lf 8560181060790966075442) (lf 6107127827)) (node (lf 516155) (lf 1135024762163740696) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 127556167467103) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 134153237332056) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8707709954294892953608) (lf 1409392645)) (node (lf 1466531) (lf 1080966176089964602) (lf 8707908146763358076998) (lf 1466531)) (node (lf 15906463941) (lf 981880382318772270) (lf 15906463941) (lf 15906463941)) (node (lf 1639371844329750628) (lf 860278798225293332) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559941) (lf 3293509) (lf 8560172032700990390284) (lf 15944059559941)) (node (lf 16040452263) (lf 810733704497561616) (lf 16040452263) (lf 16040452263)) (node (lf 134155184144532) (lf 1116992771199598646) (lf 134155184144532) (lf 134155184144532)) (node (lf 16443662515) (lf 1004423674591936554) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 3506545) (lf 7231970444888118886438) (lf 1220629)) (node (lf 136901614297269) (lf 102266661453848) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 1080981565829988424) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185273) (lf 1062957277017636932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 138549404860440) (lf 7748524324844804292664) (lf 51131384569877)) (node (lf 1630403) (lf 819754098697355292) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 828737104602660872) (lf 893029) (lf 893029)) (node (lf 909375) (lf 6124949611188743929864) (lf 909375) (lf 909375)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 8707773004689676255240) (lf 2617368583)) (node (lf 1035923583015338118) (lf 131952334995520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 1080963978207559734) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072813) (lf 81370236518420) (lf 2072813) (lf 2072813))) (node (node (lf 1155205) (lf 3342667) (lf 8707610881700160389140) (lf 1155205)) (node (lf 102816619585683) (lf 1135006071808557072) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1116994970222854202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114419) (lf 1062947375842844722) (lf 16712114419) (lf 16712114419))) (node (node (lf 810733704834072708) (lf 3391869) (lf 1098969576328855590) (lf 810733704834072708)) (node (lf 138001394393267) (lf 1080963973643681816) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 9150548944137946316878) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 1099000917913403462) (lf 16846315739) (lf 16846315739))) (node (node (lf 6936696433977169445004) (lf 1080953531236483100) (lf 8707908139066776682552) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 9150422815860589019164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 1004418174752014344) (lf 7449927751) (lf 7449927751)) (node (lf 1827007) (lf 7305577260705321746440) (lf 1827007) (lf 1827007)))) (node (node (node (lf 40133315338247) (lf 3309867) (lf 6789068428839538032652) (lf 40133315338247)) (node (lf 1342130966965370923) (lf 138549404860488) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16175079569) (lf 138550545711168) (lf 16175079569) (lf 16175079569)) (node (lf 8855513644349823500462) (lf 860290894061338662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3391835) (lf 9002893894868871446548) (lf 13892706443)) (node (lf 134702859460757) (lf 7896134284241535614992) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626206978131) (lf 117653516124224) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147447) (lf 1044957721445335096) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 89619861536784) (lf 8117414162626811232298) (lf 48929945346069)) (node (lf 1423172670715281436) (lf 117653516124184) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15101304993) (lf 9298276023513268551766) (lf 15101304993) (lf 15101304993)) (node (lf 68727329235005) (lf 990907373118521426) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 1135002774548742190) (lf 9002956967253887303740) (lf 1319067)) (node (lf 57730333745223) (lf 8043708243428550230044) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161893) (lf 666609717040283660) (lf 7584161893) (lf 7584161893)) (node (lf 17249018097) (lf 7231889363602151653384) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 828737104132898824) (lf 1335431)) (node (lf 2214797329) (lf 1008906383028650038) (lf 8560280149878373056580) (lf 2214797329)) (node (lf 14698537163) (lf 1135006073821823022) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 105012756414476) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 3350935) (lf 7231952416195958210572) (lf 5033287691)) (node (lf 1433647) (lf 1117024659922944112) (lf 1433647) (lf 1433647)) (node (lf 16443400389) (lf 1080987067951743072) (lf 16443400389) (lf 16443400389)) (node (lf 1990771) (lf 1098983323579875366) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3539303) (lf 7231925408891845099558) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1080949679992307736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1135030259721961536) (lf 68725718605853) (lf 68725718605853)) (node (lf 66527500640313) (lf 945863686705791044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 4496818200) (lf 7748479288848530505784) (lf 10537361547)) (node (lf 1564855) (lf 1080987063388209176) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 860268901815189512) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 1044957723861254236) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 8117450172732132589576) (lf 4630683653)) (node (lf 6912598055) (lf 4832387136) (lf 1098989367538155594) (lf 6912598055)) (node (lf 15906463885) (lf 1135002771931070510) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 1004400583371014164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206980094371930122) (lf 3227975) (lf 990868890010189836) (lf 1206980094371930122)) (node (lf 1974417) (lf 8043483056850111528976) (lf 1974417) (lf 1974417)) (node (lf 48934106587159) (lf 1080963973643829302) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315699) (lf 1098971775352168490) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 8560136018197622521894) (lf 10182728842672787832836)) (node (lf 136351858475188) (lf 117659824472088) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766813) (lf 1080983764853276744) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 1098986069003329604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 909828285704781880) (lf 85837127663781805736280084)) (node (lf 1459221259681833026) (lf 927840489754443804) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906709733) (lf 1004406080123928584) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 7305541231908302716936) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 8707809033486695284744) (lf 9597689991)) (node (lf 319497) (lf 136352529055808) (lf 319497) (lf 319497)) (node (lf 12322920488879339913230) (lf 102266661568570) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 1044940126843371540) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3490127) (lf 6936804515414115024916) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 927820693310537744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882121) (lf 1080966172667084858) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980582645) (lf 882810542673657912) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 3359103) (lf 8707908129171172032550) (lf 3691192343)) (node (lf 138001260109979) (lf 102259413696536) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 9150566958536455831630) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 111057050468426) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 98967724777518) (lf 882808886963765308) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1008892084880932892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 990896930509520904) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 9002677715489687502856) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40133852274697) (lf 3457327) (lf 8559955859918876213260) (lf 40133852274697)) (node (lf 11745452171) (lf 1008923975214694486) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 123157382692936) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 891817740720455718) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 990873288056700948) (lf 7600842263877932630150)) (node (lf 1098981675319574676) (lf 9150548910053085855760) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104575551798932480008470554) (lf 136347495497792) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986667575) (lf 882808887433527356) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 837759150552727568) (lf 8560172049193664806954) (lf 48932092846101)) (node (lf 103916399665309) (lf 136347495497752) (lf 103916399665309) (lf 103916399665309)) (node (lf 942181) (lf 9150666047623862812768) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 1062964968028889170) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 12080144448) (lf 8560280145480326545468) (lf 1826977)) (node (lf 48933166948361) (lf 8265105201110486532124) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1004393985764278284) (lf 7584161865) (lf 7584161865)) (node (lf 3187075) (lf 8117333079141820743688) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc2b853658a8615e25a7d365065e2d3a587c32f06462c3a9b2cb65065232ba9b1c21b06de4d860c981be909f22b4427534d84524d329afc75506c915d62ab8574a6bb179430746698cd619a42d3535b921e25264a58948a6b30cd4195833116994d5e81a8fc903663f6a7ecd3571fb206dc0dc8fb49fb33f640d98fc6a6af3f4c7dd81b520654d560319353808a021a989c7bd0f8a1e6a65bc3ad007e050c98983c496b332dc5ac535187760ed4259534f8fe619343ce534d8aae1fbc2b892c70751434e869908f036644f29a5c597004209621b3c39d06cd4d2630d80990b0e09e448e8879913e21e265bc32f065232da5accb5906462dc29a3c0190042021a9a2c06304b14d0e2f685e90fb14d0630d8808969f2d3c1918b64a67f08cc2f28254a5131a1c43dd28910f54cf607082ac86d30e741b4533b873a1d541b453398342077299bd32926654cd6339866f0b4d13c625d84f0a667026413d5331a66248641fd9204a66310041fa922ca65f13ac69a532d89c613742708d46a6574cac0c0817d20ed4cae851817b20f54ca6942881aa64f3fcc86d817d22dd3166993932918a20ccc62c5329864a0cb463a5327968e2cd41938b38a64b1f143dd8740a6471f7c3bf52798762187493c931ca64300ec1e3531f873a1acc35b8364a63b028413d43c78b6a0f1a45bc909116d4c6e090803d254a4c6694c81429077242441d5317866a1b3a98ac5c50f321bb2989c8b9107b227c41e53118b2616543b052618bde4982987c7cb0f8e1f14126831f04120ae2986c66107360384155530b8f021a14497c95712b224ba984c7e3074d4c1e2ab87eb0ae520162d98804a60b16dc30d809925b209e4981d28510b54c0697387f10fb14bfe1db85650ac60fba97ec18102fa438297dc72f0e6e1f6297cc0a104f122164a88884a25b099c12f912ca5ef16ec2db9224a5eb04d424b52bd872a4af21e1c0350785095e119806f056e095a979c30b24c14bc61ca87eb25824b74977c8a125db258443d52eb921a21264ac8848a5d31a1c94488d8a5cf1d443a785a6a5cb08cc12b526184664982971c5c10e6a182a970c1950a054b7e3308686a5bb198411e82aca5b70e3c3d152c98aae08a495e8573258f22a4489c91512254b061cc8323257b08a41d552bb8e9a066c1a852b5873a1d7433487d8a567157c2a28578a55f15841ce875f0fb1463636f879e83c31b0409a82de83bf077c0fb81e09013161c404863a901b047c0a245a98bb6016c1ee41178b52045c8e585c3235a010411c8863101a22dc08b91cb0b864ad208bc1170e8709ac80f473f8e861ef439f50e3924a217a438c7730c751ffe45d88ae822f1ffc08b91cc8b8f4aec1df4117822e171c95791ac877f0eb41df48058eea18ea3ffc62d022e4b042f985cb100a1ffa404c92312a224623ffc1170b5246fc05390a304c244bc40488710ffe216c96c4809822e46fc057916f0c36024c00d85910b1209e414f8256822f4b1c96091cf259216442c792bd235a011c015918d022e438c01e85c7239a16a42c492b304ae45bc14f861b0472216c43087ff101221c449f8279056a02848e48435237d463635186a5238e04d48c642b58ee61b4208bd2c90b2216247768ef104c244bc12b82b5022d4b6601c8238a5af186431b52bd80824af296ad2cf25a722dc406886325a3010411c52cf875a0f1a966c61b0c6d4b2e4598925928a2492964c063258f098489752c58eea1b42960d2c50b9246b402092c0822f16442c780450056049408b8086a56716442c4826125654b16431880d116e172495ad1ad00824ad2961c809127e1b42960c5a904714afe388817106354abe95792bd8b524ad495dc8b7101a4ae64318238a56f046404552af807600d495790a2a56b0eb42d483c6a55f4abc80f48cd919a254445752b3a25e0abc12b4805900a111485148058b8e473430c809310094ac6466895110b54abe00d8013255b044c04452ab8b7200fc1e352a98d7e1d7c17052a782420512952c5bb04714a8e388817109a54a8610e81f50ae221444b0890aa53f0ecc351812109114a7611c929b828a4a664308839925620e2429c1f511ee256442948058b6e00e41d8823910b6217c3ff8805119a207c492841b018218ec28f844123914a5e466895110354a5639587310fb14a4e0da80c2a523058437a818b0c7b1c9c048c843122a2532047c0910022023a31cc63d0afa18e2947c12502ad4a3630c863a824b049c09282128f4b159433a84648f471e8c3dd87a4a4b708dc177925aa4e349c4438528b8f721a1c4af928992c224b2943c951119922ee3ff88baa4ff001493f528592a221c2941c0032503186c13c48e9901223a2490c5d307b520064008920a4ff0d1c35282cea4fb1a4c30648899012222245ec801117949ee468894511cd49e620c9277910e21da93ac63b24e72334938c951124549be3ef868690d3254c43448d58d361832443c80d11a9219e4a8886690e7221c4a28872a4db0434935c911105b24d4416526982d605bc015526782da05a401552658ea6068c289526381c2042a930c06f04b1497e44a896112a90ea61ca83a8a4bb0b9c09482dea4b704a435b82dea4b307e410081dca4af07ec10181dca4ab0fcc20083fd208d0b66119859505b2096a1e0c3ad0781494e019803d00723ed2928c229074d) (ReplayFast.packedGroup 6 0x322c04092c0a7f314849c253f78336140a9fac32f168d4fce03192e4a7e3107c288538fa71e15ca9f7c5e525c94fb63f183a8a7d7068c28a53e98916143a9f3c65f08b94f962f783eca7c7065428f93db8e92140a649c221168d185e9ed838f194a4f6c1b68bc718ea086c3f693d11152229c489882f1266185c65093850aea146428e8c9b0ea64f8c56a93e51916107c287848b1926136464153e581c6197c085826b0d0d4f8e5e3836d18ea32949e888a712661fb49d853e1883e145230bc36d194a4f6c5e38c7527a2229c49988a9105e1fb410d876308e62b5464185ff01021a1c341810d0c2e4f7e2db93dda576438c31d53db994a0db465487df2796328463a822907524f5e454891327ae15d29ecc4e7168d4f5e5a384e719054f5621180b0a7970db49e58c74a7a7107c344c1ad0ebe1452341c6890f561a0a9e8c21b27994f3e1118b46a79b1fb41d453b188d64ec464153cb88e611c42338c8315aa32946458081044a1fb407183a902164f2641788a8a78f1fbc1d453858fde4e129e2c0e308b94f0e416810aa78324cc34353bf915624e2117c22f0af14ef619783a2a77708bc4b153b3968e1f841b6822309ce15d448b88ab276631d29dcd3a90ae94ede11685789087210c45453b5879e102a9d9c32f11f911de23b846f194a4ec664593af8bfe4eb632f8686a75715cc9d4c913126d4e9e99e810aa74b236441353a38a8215e29d0c119011d4e7e2ff92dea73b242415e8c1ca737199c15653998bca4d129cbc10b267a1a1a9cac8e911694e4e3a48500a723051400680c0a71f1e049c6c93f12194e2e9a59389a4d6042a9c3c0cf03b14e0e9c183a6a70b0ea49c1c8a92703244c2b9537f90f2215a9b9c85912154d964058854a4db49b49a5535983ea246a99ec83112714c262dc936ea5f3146425b52e18e922542964cc8b2583038c08552a18fc24a4e2908570a523226c48b527984de0d4a931c1350d820b82928c77f0b661e028c6c55725412d66271929092d700dc94942b58b660ad24b4c5bb258921c62d9887092cf0e549644965873a4dca4b1c55f26c92586050927892bf0e6c99e4959a6b22d624abc39526110f1e1d683c687870eb41e149538c3a4be24a8c55925c124861d78920929700f495249458fde4b0249ac03f101924563f8918c87570e541d542ab87360aaa20ec3b10839242611292628ae7155c2b943d7875e0f5a1eec3af07b90c261cc8308855b0e6c15642a787360a9a20cc3b108310c1e1cc830685530e6c15448fd872a49421d3c395074d0e961ca83a487470e541d148ad807e0f02243c3b3090d0f661d783d887b70ebc1ed43df875e0f7a241c3b3090512161d9848489ff156427f45038ab2140a22ec55d08b913f62ac84fc902722b440948ab915a22aa44dc8ad1135224e4568892910722b44414845915a2112418c8ad106107d648a81f4909b245442648df922a237a464c91511f920be48a882e913f24544644843922a210a007c89f001d219644f8864904b227c4124819913e2062405c9091015208e4848822901f24d44074933926a24ca46ec93511b9231e49a88c690ff24d443f48ef929623ba462c94b118924fe4ac895691ef256447b489792b2225a42cc96110b120464b0881091eb258447a48ed92c223b246cc96111b122564b08894925724ac49f490592562412479c92b11e52276495889c9207251448148d1928a234240fc945103d23c64a988f08b0f25442c347fd92a21ff2471c95111c51ee64b387b8923f25ac3dc491d92c61ee248dc9690f7124664b287b890b3257c3dc45dd923e17722c3c9190b0d215e48e858690ab246c2c341f590ae07d2428c85503e9204e42c81f4902321440fa405d90220172407c81300b9003e407800e9017202c0074807900e003a401c803001d1ff63fe800ea6fb16cc11c4351872e0d421a9c39706a514162ac85048a03156428044cb8ab6132a264c55b099113362ad84cc88b7157422d445f8aba117a20bc3b1082d106e1d8841a882b0ec420a4489876612222b8c5570ae115b62ab856c8adf155c2b7536784524d9a9afc39d26bd4d161199344a5e717bc979534b844e4c1a95ec7ef25794c7630e931ca5eb1b0497a52ab875a4aaa95dc5b725b14ace11692b2a55308dc9545265872e4aea2d4c3af0b5114fe29f926485730e8415c44658aca1192287c5610a1d10ae1dc842aa4bb08dc92e4319873e0c6218ec39f06390c7e1cf831e86d70e741b54365873a0d921b1c39d06c50966119825884ab08cc12a425b8466096a16dc23705b50b7e11b82de892f0eec24b42538466094a1f6c3b707d9135e2b184d689ab158c26a44d38ac6134a18bc39f062d0c6e1cf831a85c708dc17142dd846e0b72170c23705c10a2611a828887d70edc1f543e7876e0f9a1f4c3b707d1133e2b184ce89a3158c26845798abe15e228bc5610a2d144e2b085128a23158428845158ac2145207cc3b701f116962d2934aa547158c95141e1846e078295fc39f257d4dee2e086eca6f3061c9bbc90f1083252c42042578bde095a9bac5950dd921b64a5886c911b252c446536da6da1b3a9b9c27d06c54dc60d081d6a6df1b3c1e2936d916e25029b5c11f196d4da641d894087df17b42f2873a81f301bc2f783ee81eb03e407a802a878b0eb41e240218b2e008497253678aae)) (q (ReplayFast.packedGroup 6 0x4cd407e8465199a0f3427285fb081601fc5ae51018d8a1464254854f179e536c2a68cd926b62b6466b84690d36333c666944309ca1804880535b857e335c10e8cd50bfa4d6c5ae5381a702246a9adc7e709d20cd42b8935b0e5144060d99100a89303b4a2454db8dca3172a6cc0cf04560772a6bc223030e21044878574a9ab06b43af8512a9a71fc436f873ca9a31fe439e54cf8a8a53363fc93b6a9974f241d5435183261d2c1a854c98a8e1fd432b83850f41531e387831ea98b1f8428d8572a7471fe49d14c1d844e3072a61c2270ae9530637f8167061152fe29081c0a97b058437a84caa97719fc49987b8a7970dcc9e554b98e8e161aa5bd26700560b4c18d54b58cbe1a12a59c4e509d2136c2678b76a9630cb40af86f706114cbe6b88ba116f6137c5c84d71a65a4cbc6b854a5a9425292a57c4e709ca2c8283dc1b7037241ea9d6c5fd275952b627284d91ad6146c6bb54a189ce528226bc17109ad506e111941aa957146c59154a98e924e3aa53c22303155296a518d3909d22ddaa51c4db09ba2dfaa50c4e509b22e52097c133025e084aa4fc5ff08155276023808ca937122c26754998fce088c274941aa92f147c20d5495873a068410954938346109428a53b180fe4ec256acba90a362e6a16cc2d915a906762a79419033a00aa9eac0f727a9524644b88a2a91f4bbc15553c784524f1aa13c74d27ed184e29d94268c2318442c48612a887038c10c9443021349ac084548d84fa0da2428c851021105de11385570216209c4168811122205dc2ba548b8916134aa41d483034e0b6aa44c5c50dd9521e03f818aa9070784a4182dca90b0874a21546da8da06faa41c6bf0a25520646e8910a8ff03641c19338833b06740a581d8a8fb07b41a8547b82520b6aa3cc17109a9224e449891ea71f1f849c75475a8ea122c3e28512a8ef0eec1dc8510a8eb122c28884d3084e49a2a39c90b0ae550a600e815691b750a446d547190262382a37c1a704254e969d2810aa61b14d49e94bc7a5da23d45e3930ca8db213444c53cb83261d2c9e581c0a8d7117c22e85d3283e106aa34c48b2545519e11d826ca8cb02f4a31c825117151864058876a81b50341d5538da71a15c2a2fd03304be44f2a2ec841114a0eaa9f0c75327c112fe46481950e9207d425f8500a8b740dc12f9140a7771fd49dd543389ba05842ba84c911de243a9fdc57324d6326a9ecc8f7121932969e492bc9927087c645c07d0215320e1d481c118eb21344544c1d81c604225e3c9610a05185e33c82c088ef185c15f8c93194a31d43f68617178e11bc645865f19060aec60e80ed08ee24b449c92ed11560ab412e83aa9927324c63a415b82ba056c1668889100d4f5e0c993d6a79f198496e887b0d0932860ce819f00552f1e65093cf178e32829ebc37328654ec60af818a978f329430b8c830fd64ec449b891327b215d230bcbc727ae185c9fac69d25652b5618a82de90a320b4428461795aa185c1128c748c2f185c6524ca98bfe02049cb4c659056042a30bd3d708ce2f1c30b80d927ea32a46328c74a7eb152411680d903ba067c0d187f50cae1e8c3d0875108564fd29ebcad527ae0af460e8c751942089c23493fb1916209c416866725da229c4af825d257951662ba937703194fd60ef84ab08a54f5e6508ca518ea1fac56a822727ea4f5c1d554578f7a1f143d05455904a24a2a29c0d90cae4ce40ee87a1033e1d44a28c2890539513e3fa87550f4151363f1837127fd512e38487d8a893199c22e54458d761f62a1ec667055550de45489130ae9507e4438854a81300ec06052c980ca0222632c7ed178e08b456a8617259215241d4933906e23192298c7530a621e824b1c7f512c54fb61ba93eca6770dcca044c9b81c204225e3cad5178e326ca1e8c7499372f1c56a8219194251146548c9b0d3a1a5c9fd8c83286e20b448893d90add326e65094451952185c65287eb18ea0b04a0f836f18ca09f499d81ad193614749fa8966a88f1f3415c5445a87231d2a21c52128831f842b9543f922224cc416890b25da038433092df12be0994085543d88e2329410c86170fda4b249e6836f06ea319465486570eaa50ee3fa85470f4150e61ba8516a86f185c28c851d0f421d4c64d541f95aa329465087ef04324f344548913283e15d2a1ac19328671d2c1a954318fc650be1d48781285b24fc451542b918e244248cc919285323bc266540580fe042a964c8a7126622a446f882f08ce501496454278ea650960d193e0a84708a49c25421a7721a12a0fcc8327b23282a0ec22700fe139ca0dc57526ee062aa0cc0d502a20762415c8411055505e43288b8a82b01fc273810d282749ac2ba5411a5da209aa07c3a7281b210c0c5540ba4ce0c729fcc0ed08bd145e10d93f881971d7c28b40c58196031401554098e96064c1cb85210fc208742ab890b121a2254424893f06a60d440df81c10f021dfc92880990c361a9408f863712464a14442858704f20b3437e866510b1501e20793c58cbe4f12a02c4671906322c32f940381c6117c1fd8686a80303849ffc3a9279204229fec66127a24efc34253cb8f024ece427895c8c2f4ecc1c78616a73b066c3a683528c2f185c9e58ca106da2f1c10e8c83057e2b540408c75278e22a4417939ca7674f2c6508ca92766320a9fdc4691906) (q (ReplayFast.packedGroup 6 0x24ac01e8863107605140a1837906921dc474f43498692086c5db95130da21b3c1ba87e3066639dc1d38e73114a0b944468e6f29620b323b8c03d2a522edc14d8e930db6218c41d8143028a216c44283491d1a05fc73982f305d239dc737836f059e1abc24d8e8886f30a6c1bc8e928db700f411c83798b7a16dc73c844d1d350a6e14d8e9f12960a6c74f95132a5200f44318861107624ac36d43778e6a0d0214dc03d053639e42de92b90b7a00f445b92ce85371464a94803d176e082c3e582050fa21b94374849f1d1a3a2428984d306ee06dc14d8e771d360bcc2db8e7302fe53ca1bbd529007a051441988371072238c481886106ee3a0c27a8525090a52b426d8d4086ef10e421b8dfb25763a6a1a4cbb706f23a5c2d88891007a54a411c886310760d2473b83771d3e0bcc739952b02851b6e15a8e9b053605121bdc7170d9d0ddea8983791d2e16c4448803d047221844958a630d9d0d264488137073a07f4102836d0db639bc1bb8dfb03ae06cc5e783471cd60a3c36d8e6f112204dc0fe820506da0ddc0eb839d1bf606cc5e7834706920e7c5e682c706f23a5c2d8803d0472218444e837b13860e845d7885b1b1e0e4c74d95070ee2161c2e785d12a290dde36d8e6f06ee0d1ca8e437791221b6c73794fb1d3e0de474b85b1007a08e4430889d10b62214a9482cf06ee1abc0db8e8909363a4aa8ec28d1cd51b6ea7d8e9f06f23a5c5db82e90db553ee1b683791d2e16c45db8891007a08e4430892b10c620ec09b86c52a260bfca918e89254e06cc4b48dfb05323a6a448c379176e38dc44882f51d2e53ec74f951305ce39bc1788e770b62549c73583472a3a0a646fd803929dd549ea89828d051e37ec74d92bb0eea1b2e430892b0d9553ee5db82f51d3e298e38b8e8c91230de474b86db84d239ca1bcc3792a5200f409b8bb70db615fc2de85bb0b6e39e474f8e9b1122051441988e3094a53ec3748a62a9f707f4102845103b1298e74987c303fa2f9424f85791d122f7c28d848891231b6c2db8e9b0b763a7c2de8e7906f253ec14dc1b5036e0a6a36dc379007a08e443195271d3e1b6c41d8bb7007a54a40a28143042e363c1ce8393073e0e8437286e91a4a298c66c8cb9186252c40c9815f112207d407480e510151b6ea938e9f06f200f411c8863107654a41ce8143028a54b473b8373036e1b6c749552d976e0bcc739952b82fe3a3214dce77053637eaa93d51306f200f411c88611256218c41d9526aa271a94a898e6eaa4f0de4a94803d073e1b3c0a195271d1a13ac65755298242047c74495231cdd549e367803d0286549c1968e72aa4f0e7c36795258e260d02a91c39d073e547e09a86c105c5544e1ce839f0d3e1a8c17181351d110de671b83792a260a546fd55139c6e0de45db95131d36541c17b8e9f0b760bac737836d2576547c42f8773124a18dca91828b1cd5548e95d88631046216c9428039260a4ccc04c9509069a198405e821912be06fc4268880aa2754945db837905d639bc17b8e9f0d4a16ec11c886112561b3c1bc8bb705ee3a7c17895231ce50de65db839d073e0de473782e705de04a47398e9f05c616ec34f95132a4a08e4430892b2a461b3aa92c039008237ec2288e78aa471c6c746551386f239bc5db82ef05ce544aa90d2c310c1547e9ee95078c36541c735551d9d3639dc3e5839d0f863a7c3ce877519b1546ea8180bc86f3539c1bc54e98006001413d8873059d0de66d280331cee546c14682991cd63a6c1a385b70472218444e83790eea1de4a748e9eaa3736946fd951b073a36945ae80831999546e0198e77068e39aca8b81012a360a3c74d551b8b6e4aeca83886310be208c49280c306e618eaa8cd2bb10be24942db8636aa2f0e84a7255158552220c48f53178d4a047ca8a82cd1116221441d893b262e050aa8ac3290656050c9b486ceaa2739dc7398e9f0f961f0c1cf87d11d361e743ba8cb906561cf469255118d6e0b72a87c36f18cd54362538e78aa175154060550981320302a83c39d0742185430c8289015e3a0aa82c61b2665540e40f885eaa030ffc1e24bc983ae06cc5dccbbb17720dc45e454ff8e2e11daa7ec041078153e62f183eca9ef1abc0918486a9c705fc0a154dd96864c6e5a0851b1691313e6298b3b064a31a25dbc39d073e538c5db8e6f05ba0784a3d86b71d1238dc6288e9f26360cbca6e4c158d9e24ac4304bb7873e538c1d08c15073a313ca7b8bb71cee0a5414b828b1bf63a6c7358039257609cc138886310be208c49294f8a9f7129474954f9873a18ec060876303620e425dbc39f18a20e7462787cb0f860db41a3837106de39ac62d8bb7051e154c3d054f78b7a16dc73c94f588863a6aa71c39f0672538aa79c1431072218411c54f18b761a94a77c6cf29db250ca75c8650471185e0808616a9d312a474954e787420464a72c69b0581538e739832306522ce2a70c39f0671537e3e187d10e71537619c8e72a9b70e7c1d0806304a552f63308684a88b138ca5e5443872e1d2c42c535b98d20dc462f51018fda08949ff46bf8d7e51125e3c74b0f01254636c86e726691b6e36d854119a51b6e2a78bcf29b6335c28c86c50ace153429a8cd919a206543a48c5d0db61bac9ad8ad9220233549a5890b11ea254420784792696243c462890b145228ac22a8bc7184a) (ReplayFast.packedGroup 6 0xfca6d85c78b5e171aa89c30b067154462718c8eaa1b0c6c4ac550787764bd2a7dc3030599385670a80f91bfd536e2b1856508020fcc6ce8e15295701941f447838fc21e0a2a5c7f50a964edaa3dc4cd07f61c9aa26c75f035a0da2a17c37506e62d729f2c7e30e9250ba932c6191b3f16d46cf4d998d5a1d2c1674b1b80de4f921eacb1b29562c72122c7f70e81059604d8d9880bb161c04c9285266609e41d988e30ffa1224243816501d209141ea9265112e017298cc58509114b462f183eaa5970514962c83910414a6e94d92baa54f121c00583dca53b06cc95352758ea6143a871c59504b13eae0d9929c9f4b026c05e44198136186420c4f9d87f648ba7bdc30b04b13d9e1308ff09e9b0c2c16f4f31907a050a795d3192575135e38884d69deb026c30c927508313b7601c80331f793b0e14181a906c53a5e09182cf1c33386411c4e8d807a0d1c08f827b10ea4a14444885b059e15fc11c4869a72a4b3a42ec86910b9302e2758c0a9cbf16f496842c9913a027c70682c9052a3832164cec50536390c16483051dbe0e7c19c83410dca0bfa164c11f007a0a6479b8295051a16dc77e8ea504720d1c42d8885059138c61668e19910a216a702d3ed10222282641c21b1905090e09186af0911090614d839d0742090c12088570ffa185404982889beb00341674ddf9156253a6cbc7e90e46253c6c5c8ab075502763f483aa80af027402b800e995b0e741cf8cab195a0dd45e5496981c20894a26494d8ffa20ca1c9c6cf26d2051204fc2c30536027c2de85bb1d2e3cf41748e7e813f0e4c4b48ddf129a0104a91829b1b16545c6cb8f7b1bea097404f4df585363eac5ac8de384ba3bd26eac389060136d62ca858d0c1d367e96792cb0c6d362ea8b8e5e929b0a6c12e839312d2377c4a64d898ab6121a4a6c29b04be25346fa81111b3d25360209523129a362c70c8e0516b238c404fc09f12952d661ce839f1b11253614d825f129a04445ac4d898d6e0ba416e4b59873e36d46f78de30e6a0ba419d494d8536097c0209523047204446c4809f1ba90e4e4b48e0d1d1a390a04fc6a302420ecc14d839310b6218c43088e3107624ac2438489254e050c36786d109c61bd40b087490a3e065410b87dd0e4e2d644a68053119207d43fe809f0a053a3614c8f371d1a0a5477e4e8d807a548c78f823910b6218c42f92851076249495381b71e5610f478c8e8d051a3a92746c61b0c760dcc98e4e898d464b124b4cddf05360e741cf947b05ce25a473fc25d1dbd38a615f860c92d30104a76839f073a51ec17392b90d3e496c4b48e311c0a1b3c38d8e1e92d30e7c1ce947b05d60b9c95c82c31c5239fc4b48edd0e363c1a4b4c69f0e2625a42c685950532183c7d24e7f853609747614e29853609741cf839d28f60b9c95c869f05861b3c7614de98536097412f8db49bbf098414d4dcf80864ab263ac92518e9372630d88709b3313d420d4d8fa1c618da14dcd8f088a0a6a63ac41b0182147c946429b8536536c6e48e7f1c5216c41358d990472217c49288631046216c9438d8f088210b473f8e290b62377c6e7928d0c3231d26e4cdc91c520a6ca6d826b1bd137262218d8f8536363c746826b1c51363e73f8e290b6208e471485b10536363c43188b71b920f1273fc29b29b600cc01c80411b8611146cc4e298536536c73f8de3006638a47a68e891f4a11447ce4e899cfe378c7148f4d1ece3cc474488b3124a53ec1d086370cf24a2606882c09ecf11147144f4d9cfe52b42db84511f4938a673f8e291f4a3d9c7a64f9d9e6208e4a0b8e889ecf39fc22194ac9e9b39fc7148fa51bc600cc11c8e7f10c622dc74484431e613ae604d84189d1300cc75c4e299cfe38a46f180330b6e53ec7448f6701364aec42d886310be4a1c41188b7124a106c060863b0a3e3e742208f311d733d341e24e899cfe53ec71485b71bc600cc7448eb92576026442d886310be4a14411892504f202f431b863b0cc21f7c944895ea9f7186c30c8eb91d123d9aa74c34729d14bc607692f09e9b39fc14d8d8f08020fd47a64efb8ef22eda761c39f1df6496c76154f58132026c7528e891e3153ce45783c4a95b16c42de8f30a92f01042e352b9873a0e7c74fc12905c5024604881869d371b9439d4e97873a0e7c79e95111d8937261f984011b913a4e04c80bc9d1b536c6e14dc9a9b63722744c39d07423a0e31480af051139fe5e7829a9cf3187420c4e7789d235a21bdc5ad06f539ce1ee84871cdf23a44604e6b8eee548271bc4dd1af536963e1839f0fa236926fdc55d01da07d26d2c34106721b9439c437b8d4a0dea6c7c39f0742096e2f7806f04b52f3e1cf83a1267d2ede2db823921c64a3214dc89d1cf20a6c7498bb71bf600e45e7885b10c6217c9438823124a110c2168e9b1d0616dca83928d18eb026ca4b80c0979f2edc6fd889d1cf24aeca7a4bb7913a111473c489d808216f496a477198ea06fa14dc29b1c6e129c73c85bd008208e443188b70ee239fc02085bd1d1a0fc41e247718ee20a6c71b889d1d2e129c73c85e304161f4474684d314c60fb40328da494c700cc2de83ff0b8d270e43188230181227614d8e371d1a5434448c5b100820ff42e347718536127471b46db8ba60f5a1bcc0a10c3a106a1a4c09b01810a6ea94829b1d261b6c42d888510c2)))) (q (q (ReplayFast.packedGroup 6 0x379c25180491efa12ec77b8f4f1b2a055a09ec13d126a13745a088b5120a22e441e85191c6e3cd42b1856103621494295843f1cc612bc01f83bb25ea203476a443f906e128c0e98f7d1e1a13d43bc8f69087e3ea249acb41115e238c94388371bce128c0248f7d126a3bdc0ab81d31f5e10fc7b484f5090a120c006858508353bde41b820d0f9e0bbc17a86e52a1a3bda49ac83709463df408e812912693ebe7d485190f921f042af85631e1a1e843bc8d7301b254da5a0ce371e6a2d04a7e4de78ac2146471b84af0ac620dc35a8497003a04f4731817d1b9e379a71bc445106e127c7be8f8f027a12ac731817d1bce514c7a784bb094a3e7c2af856303fe081c71681d9036a2ffc2738be897fb016c2ed83da926b3b543578486906f20dc49a84451e6920de49a8f351c5a3ebc71b8837085a3da241bc83708823e7a41bc09b28a63d3c1d78047076a158c2b084f51efa4bd42508ed51cc6047c01b81b5028a20cc41b87fd103e014405d8101010d2fde27a8bf717fa0f3c5f54faf9f5e3da449a842d1e69201e47488069f5f379c49a8f35027a38dc96a8f9f094e3eba96ac4f51efa04f42508faf9cc605f47c74d999006234420c493580823ebc2dc92d491374db496740578d4a20f42dc83ad126a047c36886cf042e06546cc82cf059a147c280837302be23e447f888d1136204ca588057286938de09e87c10abe158c3e785611f1e1ce473b8e371ad539de2af85630ac2138c73b537982c2088c26e87e126f215c2a9cc8cd078d54963f3918ca977019497f549796823e3aa29c5630aca52aa961d2c311692d065a083f11e9d2e5626f8d3c962f166c24b4629904220e409f447f8ac21594057c0af0c5210aa21ac6b705c104f609e8f8e8703131c262845908ae4d6209ec13d172a158c2b28b17076a129c2528499089e113421a8e631f5e0e047be8e2d1f523da4a4b83b308fe12ec01b809b0c3216cc7a783e707d217340289364962f2e543e087cf1e6a2c5c7d783810e7216e4a2984db09b226d41df88b512561b3ca4bc5630ac211f43528f7d25ea3b52a29cf35162e3ebc2dc87cf0f821ce45ca855f1742137ca4b4b179e6a04f45ca84a90936398c7be84bb1e9e2d044568b17115d2d062b1856507fe0fa40328de6962f04f458b842f1ed12c5e2b2856302423cd401f83ad162e38b404d87fd00a20fa258bc449027903ae2af8565162d039e07380eb0ff92c5e5c384db17150e062af856117322e543e087cf1f1e1ce45a0413d827a2c5c2af8ba3172a3e3c26c8b80827b3e7c58b9453070204f41799368a943146c5b554539f3e157c2b08b1707aa07fc1038f0d03ba1de414c8fa8a85b50b43be413d9f3e2c5c09e9368a7ff03640ee413d827a398c7cf855f0ac22c5c0a983d4827b3ebc7cf855f0ac22c5c1ea81b1070207fc103813703b64ffc1728ed5023e1a9401e85bb027a20cc41d888512820b3436783032a494ffe7cf8b1726d3157c2b094dc9e63158c2b095069b2b008c00e812925fe3b542c98243085613d47b44b1787022c5c3e487c1173a195c3cd4b9d8dbe0d0a5a0c4db17352c5e1c087c90f822c5c5a08b538dd21e7a5a0c76305ca1e641788ed51f5e398c08f86a50b7600f40a193690da12c5e3e487c10f420bcc3cd471583fe081c2b08b9b0a3a2c841c6945287033e7c3e487c10f9e158477b8b530e762e743cf8b41071a4ffc1c08b9b0a3a2c821c0cf9f1dee1f043e78b530e762e743e4879b16821e7c1c693ff07023ebc6ca85610fce1c5458b833116d52c5e31685550aca147458b8b110e9a192c7988b1ea7ff157c5a3cba106622db25a0cb530f921f045ce879f0f361f3c39d8faf1dee3e7c6ca855f168e1c545a187e70c5a15542b0856516822cf428e8b0d070e192c59b8b450e9a3cc632f94ba973b3e7c2af856129ba3e7c2af87c10f9e2d4c39d8faf1dee3cc456a8b9d17412b562af856107aa07fc10385650a362b545c687e702a607640ed80b3019e0db455a8b73044e038c9ff4f318ac21f043e78b530e763ebc77b8b9b173b1c6c7c74b539f3e157c2b08f3116a61ba41eac3d529422e642908b9ca943147428f8ba296a73cc477b8f9f03fe081c5a9945382a6076a5a9c20d0f9e15841c682ed0636514c5a98b6b064e1b945cd54538abe1584a298b6d16aa0c9c3728ba0a8a7146c5b98b5b064e1b9456a4f319f3e2e542af856116862d0428d8b490dbe2d1c26d8f8e972b157c2b18561171e2e445ca8f9f0a3a146c58c8b971e621ba459f4f318f921f042b1879f071a2cfa5cad5391e6a158c2af8b9128a63bdc3e087cf1f1e1d04a508b950e363ebc254849b1cc63df401f8121115a3cc445c5539a8a63bdc3e085630f9e12947d7873b1f1e1c6c5ca543d81da50f2a9bd5370ac61584a9c553baa5a15caa9ccd6d0a3a3012a9bc5630ac2146c2908bfcaa6b13bc47888b0a91f03b4333948eaa671fb432f82252a634f041d5552f8fd64d2ca96d3a90d0d54ae40f8802aa531fb41d254538ac6157c5c88561171e0c843e081ff2a522e4c15e8b690fde259c28c851d0a362c645cb838f28a554a62b1855f17221fac2b28b830cbe0c84343893911564af45b453c1a782229aa6dd42d0efd35c6389855f0ac613a46b84d9da9b638b4130826b1bfe3674a93c0632a3b011495b55158256125aa6dcdf91c5a) (ReplayFast.packedGroup 6 0x36b4a938e6c982b10c400748378252055a029c837259d003e0078d6b1d5a305476584a700a6186401c813d0b56127477b83b110b6218c45b92cf1e463d042e886a30b0d3bde95d80529dab4a1c20c4ecb801e12a46b54ebd9b8e549c73e4c158072014c254813d1ee23af460a8f049d7b12747ad86a30b561dd4a90937c982b30543e087cf05e21ce41a14c15827a09a47734053827a014c2e7c26b1bd9014e7b6804500a6547400e854f02ad014e04d83b1093a3e0409e85cf05ce3b6401c8d950246216c3fe805100a654746f640538ac6159402a80531ea603e474e45cf893a3e0409e820d0f9e3be460a82f705de3c4418d8ed90b6200e46ca81230d5e3a5c42d87fd068e22140288ebd059a0c142e78e9c982b3be424e8f81027a3ecc2d686a30e3230546ca4ead801e35ac24e8039027a16c475692cf117221946ca4ead827a16c475684a71e3a3c8c2e88ec707621abc6ca885b0b0e18741478ea89d5b129c09e8f3109520a3c2d880391b2a216c43188b7259e3c747a08f230ba23aa41d886a30c3a161a72ec3fd26dd393e11487ef075638e696393669c5b518c1e24d6b801e35ac2208e469ad7393c01d813d0b5e4b3c45c8825001e159404d855f088e399c05e9265020219e423c40eb8ac6159420083e900ca368a007c0b303fe081c00780eb1cba07646b54dd38ac615942ea85d31c7203e47254d6b9cd204f43e0855f0f9e396439c87170ad215ac3b3c40307ee368ca298e4a8ad72fc428e8d4681d7003c71680eb1ad61d9c250813d0f821f3c39c856b172b12842b484f51232100c1fb8dd728a63d122b5c5551b263e6c7ba8dd30ad51d9e716800f01d635ac250813d172a16b438b8f750d4604f47568e530baa1d9a756c5d30ecf1d9c6e9c61908863e525cac55f0ac615847cd8f8309ea374c5ca8d689ba7158c2b084db09ca34ca6b5c13d1ee2374c6b587171ec1374e3e087cf0e7135ae09e8f611232100c1fb8dd328a63d0a48cc55f0ac6351ca518d389137158c2b285d50ba63a1c07c8f4288bb51c422e45818b0a1604953480781c6089ca09810a8ecf0ec4a0f81648ba3158c2b285d50ba639f407c8f168b9f0abc129456b89ea1a8c2d683b102ca234c443892b11d2215436484830912173c2e885d30ece1db40b1891888230ec463a8123100d03ae716800f027a1f043e7873908223c7407582611cf903ae7a08f290e2e16b41d885630aca03e478b85d30ad213d47918e6301d61a7c2c3893b0d9d15a62af85630ac235ac6bd84dd173513ee2af85630aaa15842b28d2f1a8e350469c845908ae15ac2b484fb09f2130c26093588823003c716813d0822226c38b8261027a3a44a938e3784d6376a44dc89b1c6d394e2b185651d2203e47a44411827a10442ea85d31ce5104609e8f9b07fa00ec2d792cf115e4a1c7b88e5311760eb471b84ad1cc61654756858708223a8ca93826b1be53ade031808c8823157c2b085a917fa136c271841117313ab62b1856507ce3d5a44dc5af0b0617542e98e730076226a739c5630aca3a8c07c8f569c6f00ec2d783ad1c6e3dc496788af250e394c2c386190c3a3ecc1478ec081d7157c2b18565082235946ab84dd01d5398e2b185612a29394e2b185610b0a1a7c0b295151f0538de01d85af259e22d44958e370959390609482e09c6f16bc2b185610256125c34f86ce9c5b003c09e85630ac23e8c2d68e2d1c6e3cbc7208f7907764bd47698f890d4a0ff438b936e9c83003c71b847b095938fe08c84789c6f04f47d187c10f9e12847bc87391f121c5c71b840307ee3784a298f4a9c6f158c2b28e3709763d2c07c94531d2a09946f04e378ac634e2716cb410002001401d802f1e5e378425094531ef23e247a586a309760fdc7394b418ac615942ea85d31d2a03e47a5400f816604f40ff8207001e397472781d901362d047338e2d093e391c2d7803b259e22e441280c103720a5c7204e2d888612ba6cac5b125b131d627a82429683026c09e85ab0c322d04729849f1c8e00ec96788af117222cc943882518e92d0630c813d09ea059446b88d3250e21e44748923048638fc5a08e3b0b564a343bc828b1c812d0609e85ab2a0a4a341a287630ef239041768390801f12ac716813d0956128c71b8e6301322d047c48f791eca3cbc1d9861d0b5e00ec96788af11724a144718ead1d5e3b4c09186af090e003c2c384bb00a2173497f8f4a968304f425584a31c6e398c04c82070f921f043e78d951eb63d8478e85af00764b3c45788b911c63adc2c28ed51d961adc1778eaf06d24c543a0832104c22d0276ac4a31eb60ecc7b085630aca048c243800f097601441f48f429d6f238c94283b301323ab47578ecb02461abc243800f0b0e12ec02885cd25fe3d0a6cac61d1b2a3c8c27a816511ae234c43c88e904863b1c7568eae9b2b16bc01d8d95259d3abe35b812905de0b82756c3452665398e2b185651d523ab47578eb31d6e16bc01d84f5259e22bc94388e302ca161424184bb1d5603e41308e6c9c6f12ac059828f08a538b605984529bcf06e40604d958b624b4a5a0ce871dce3b2c185925a901b4e54121413d9c6e3cd409e8e2d007620341e089359172219472f483791722094060480d9c6e525c79a443faa12518c1e3413d9f1e04f42248f9e827b20dc2b08565168222bc4718935027a)) (q (ReplayFast.packedGroup 6 0x200445788e31176157c2b18e3702fa375c25d81211a6a088c1e685830aaa1f3ca59817d09ba180c6eb8d8707ae121c32f87eb0d4e1aac9c041798ba217cc06a8ebd0b5e00fc1e288b9103220f445780590f82157c2b187cf0ac215945bb8b7916ea2dec0bc858107a60474090811f1eea3b34a5186b70e821b947a643d387a60ebc2aa813f01ce1ff410e81950826130c6c98ddb1eea021426380b510a1130e2aa84c30976364442984fe8b0315842b186b5092e047465b4179826e158c2b085190a3a12bc09f86b5023a125a06ac5d11d7a157c2b185611e52160406a8dc702fa2ddc5bc8b7b0976528c79186df09362e0428d8f2e81ab158c2b080d51e461ad424b80151d6e016206ac581026e3ca42e88ebd0abe158c23d84bb024216c401e80d51f563c0438e817f02f23b8c1798c8f095e14649c28c6c8e3b16c4090803d1f563c042b18f2b02863cec1348833106a1e6477188e311e20bcc24284ef18da3254114851b27c903566e98e1101aa01622c0cf290ba23af42f9800f0b8e38442518f23097612a479785630ac234cc27a84331e3913ee35b86ec89e30bcc1a140d580c64ab202cc0591d21029617686ec811313d498c816480b317cc02c8e7d09f6003c2228dfe80b317441fb85830f821f3c2f985af0082016400785c71bfe022474584a30e722d0448c4089875e158c25d8a6914d60f1445788bb11c616041ee858700a21a8c3578ea31ce20bbc0524059808216bc1de85d107ee36341d785830abe158c2aa8565026e0f1445788b9116a22ec471883d125623cc0448e9501aa34e474584bb090e12146938d3507ba1abc07380591ce213c4259817f1cea0ba463d44f187ee04fc278871d032a087440894729a73158c2b083bb25ea126c69c40d58ac61584090811f1d16541c7384089808217441fb85af078a22bc45d81370b06157c2b181ff040e158428c8e151a6634d41ee851d00a201545f48da903b2035406780889c2b14642e883f70b5e04dc1de855f0ac6158425d8e8b07764bd473884b7023e32dc6fcc4dd265a1b9463f4d399ce20dec75144fb8ba20fdc09b87c10abe158c0ff82070f9e15842f98d391d2a13ec74384391bfe07640da8be917da2fac26d851b0ad62fcc36f87389a7317441fb87c10ac61f3c2f984a50e722d0469c849909763a2a27dc5d107ee363409b856303fe081c74a84fb1d4637e424f8dff03b23a2c0da84bb17d113ee1fb87c10f9e17cc36287170e7213ea6fcc4391d0e158c2b084a51d2a127c74584bb09ea34ca6e9c043008e38425cac94b2606254a5a0cea30e2e3a4256ac36f028917462e88f6891374a647b245d18232514c74080630ba2164c2af85610aca11e433c869701163d4c009802d008e10ac78b92651e8517562a781d88ba317442ea8b951ded1d9e09094e28ba352ec7408063041a1f3c16185d1063609622e8d4bb1d024d149f98767007a16c414f8e81113638541578eab013208e442d9285110a09e42c285d091373a04448c0631b9d1d9e74085f3001e171c3b38e149117125c259471586160b7c00e8f7a8bab158c2b28f348b07174c2ea85831ca51746181830b1d92047c16645838ba617544458e730b06374c2e845839122174c2ea888b1ce61c5c78287cf0be61f0439c85830b8e129c38a45839122174c2ea888b1ce61c5c78287cf0be61f0439c858309321c562b08b9b0abe2e845a0871515a9160e44885d30baa222c73987170af6160c367894110763c4c0908f6491233d3c2e985d50b9a226c0be88911e1a2e56a298e8100c63dea44dc5d50ba61f3c2f987c111161ce47398717001e171c70a8dd30ba2129c21c8b41172a226a6e9c7170af6160c72e48918ba617544458e730e2e15ec2c186cf127622142e6817d1e1a514c7408ec9268a047ca7d488b8ba617542bd85830b9a158c2b0888b1e260eec97a84a3093e1ad46e985d1092e00fc1fe811d003a0f1465b92ff115e05f47408dcd1d9222147ad488b9e9e174c2ea857b0b0617342f98891111637e4090803d02fa3c34a298e81268a0c0c1858ec91c320b32445c891111617542e98f6984d63c32445cf4f0ba617542c185cd0be6514c740934500c63dec1818ec902460b34445883b1bf23d9601e81429eb753ec9a24891912217427a7c5d50ba63bde1348ef69cbb010472e4f359d9203e47384f138ac6159474580f91e893c362b185651b9a03e46d44f058d8a174c2ea87c10f9e17cc39c94ff1ca53bde2b185651dca03e473a4e158ac6159470a4ecb84c209ac6d440a580921f2410381291d5e00ac052836903a6055a723ce472a222d0a723c4db09d22cfa6fcc4ab0b8d173e2e3800f0532173a3b3c11126a9171e09e87670b8d029e2b08565014e10aa3b3c7671cb1171e0078df9027a171c2228e468b8f01042e34ebd87ee0fcc7944ead844e49b26cecfb31f461de47894d7d9eda13d47c04c159afa30422e7cd9d09563842007c13d182a003c73385cf04c2549c74e463782023a4a075c02302ad003e31b800f027a03ac2168e4681d700e42d88e6d078a03ac1f98e4a9cdb22e46d6c865257535ae4128e928c6f003c6b5861b007204f42d8855f0aca10b46d686370cf24aec43188231d2638ee08084789b5b00e42d88927116e09ac13092cf1d7935f66be851d1b0135ae007847f1c7611fc09e826b04c2) (q (ReplayFast.packedGroup 6 0x352aa9fc58b0ced54f66538375178954de5d58375183d318e5e2836f18c554ae91983f5243d548603483eaa6634ea49985515879e2caaa88c201063554361dd83b509595416a1a84b2aa0310047e254ff846a08dc525929d145153ee29a850ea9e751b450b52d586664b5292fd25f178d339e3a48ce6a9c714740ca918ca993137c59f54bf86420c62248c539092152ee4d0832d143152c61e794b10ae952ce2ef860ca96352049fc547b803e0faa96ac1610dea13ac11087e906ea255c96a88a511de2524a3d409182be1bdc04854a78db2529aa54c31b063205b4972544588f623bca2254a78f8e1efc325854d0f35528e24684d2a93b192c3cd54978092055aa49c1a106fe51e61688366a8e7153c0ef546d846608dc18c52ff842e15c4487890d1082212497f81868ce30d441b9819328d919b6338866ca8e304dc36284b2a6ef4ddc0c244918922364aa37c48d28b3134c267816f07d5514e1dd83b7099d50d611b83bb0d82169aa15d2a30671509695183408f5301b418f4729a4d21352392c7290f521c929f9c48d254515be9f9856e9b23057c6c848db81da059c46d54198e9206543bf93b3a76606fa9c6d38d178d236e1e786ff11b550560d1853d0a29504ea9580c081230244391540f8fce15d2a01c2d1257d50060b8831ea7fb1efc3e68738a7e74bac27f489387321bfc44994c0a7db07dc28948db91b6117a936d26d1a8a13ac6bf40f3845603ca9f0c543096d4ef60af941aa763080418f53838fde4e0a9c2c7eb0ae94cc63f5856ca4ab4cc492a538180824b3a9bec4e709d233fa9b7c6eb26cf0f242e553558262084a7d4c7eb1f514d163bc877523a94cb63b28858a643176c1ef531982e20c7298ac03300723f2a94cc4e7298549ae837922107ea48da082d26b0209482e098929891ef086c0f2c37512ad071647b88a28387070c832904d07e2410a0e1c1c324160fe490d41c387ea0ffc917418d8386078c0e24189831a07940c452ff83d606fa65fccfd197e0c945be52f5866a2dba96ec06b04b14b665c983cf17114b56110940ea5a7498c18f52a78a761e6a94ec1ad06d53bde03792e48c7b1bdc31e8ef6a4ab418c92a903ca537413c83883f320894a661aa82e0a4db139c2748d4a9f5f14d424584ac9f571f9c11184e90ae93ea6273941a91fb08a447e4f9fa85615d27c7c3cf09993df605f9463077d3dee09482de9edb0fec200920a91fb1fbca1b88fc818704bc24b40bf8186000c05f4f6980ca4b424a6c94d02893d6e08f81789e9f251c39142e38b1a16241858f7b003a0b8a74bc6af1d2d3cd601c929a9e5700e47954f1384465162782c21f282936462738d90992b089464a4f018a3652a216cc06b05b13be610e94be9def087c9d84ee98fda4ff2773c22528013b8e2da83be9033089c40c45818a3a160276ec03725393b3601d92ce9d8316d49464dfb873637ea74cc54f2831326e1128c9a9d17089c9c24e87843e4ef273ac39b25b939ce0208edc86a30dcc1a84e718eaa532272ec53d2925394e10d93ec9c3b14ec9f04e198a7a509270ac3ad264123f63f788fc8a7f158429f405980b23a62708ce111c2a28ec1b789da9c2b0dc41ba89be9c2328a453083731381382604c92809bff16e4a804df98e2251e26f1c5df0bc21f626e9c3831b7f09f4a264da98ae6520422f4d938346144a6c8c0830652529a6c6c06d07d134e610081f903b132de0348212992b0e8c977895e98db0cdc12a4bf7853609846f14b418d7e0b82079c56501e6084a4d5c221030d26a611983b70bde4b9a4b3c9a91356169a48cc21b044a088455248b19206239a429ca8509ba2a5a428c221174120d61b78bc29067197c07188a9114e20bc46f89332806042a336c66d0b4d2066070810926951c763f789668d57038c32f845e8c2b1efc3e3879a8b9f1fc439c45c78ac251ba2c1c6e50e7d16060ca84fe8aab08740df44ff843a0702073c0e301ce206c05e44c39ee211fc76041798d4a0b3206ac55f0ac234f45f585211a85029e2e881ff040e17cc053849f01aa05e47118f75001e04dc25281d90be6003c7c481b50ac615842b2842d17ee3d820bcc0a7093e05e426184a51ef1130e05384ab0ba2029c25d84a50be6171c2e880a707ee05e402c83dd0ac637840be8b7682f317441fb80d5014e05e425d85190ac607fc10384c317d212ac0ec44c38976157c2b185611a66147469a41798a3217441fb80d5014e127c02c81ff040e17cc70e800f036a04dc0ec817907bb018ca4e41799bae05f458a40d5888a029e2e883af0b0617cc75e80d50b5e05e400785c70b9e128c1ee84c31c463e547ba8ed100821abc053858729e5029e30a8619014e3d82261c3dd0be605e42e384a301aa17cc2e385d11d7a0164a9385af00820f1445788e304d6375c6d88413897653da1eec5f302f2171c007805924b60c2c1ee82691c110f762e88ebd01aa17cc0bc85cf0b8e016492d830b0946104c2d78583086609a47748ef91dce010425d8619078a22bc45d928707ba002420d84f509523bca209c2691de105e69d0817887a71ad424b417981aa174475e85af007e0f1445c883d026e05e41e98519095e38dc2b086b50ac6125c08e855f02fe05f46dc8145036e37e46df82f318f50f4e0bc83d309363e240be8de087a705e42e880d51d7a16bc01f83c51162) (ReplayFast.packedGroup 6 0x35866a183cf1ac12fee1e78bfa8d731af435c87d8ab4b179412c46b18d661ac43ec539b81da4e6a778c3752b493bb67788eed042556863f795a0ac871ecc39356418fda568611495a0ac7f1c0c38085a6ac7b0eac0f788a51082521aabcc6452af1532e11294caac771bd42718726ac731c1439c56379f4a4a5c20c5635844a01f4a65d4cb02154ee69dc92dea90f087ca43563391da1322421c84329753ea60418fa8a9871faca6156318fe21e6ab17c7b30d0d58b619992bc9f170a6c1308f8aac571c1426a562986ea320ab13c66101c232a2b12c3e72a9617ac3ec56239bc61822619c65f0cc230caab9d21d2ae6419ab10c7f90af1587e11982b8ac3b08949e65447a88e0c7a1e9c4b707a612bab0dc473058101a603483e8ac3308941d4487b8cc20ab443d95ab8fca56aab01c6672892580c15651dda3ba47d4200902ea8f71664a3d5617871e585632b87a2ac271eec3e2873cac2315443d1560f82e237e49518ef725a5583637487a2ac171b84b04c38b0f45581e36f85cea86f1fa411492bd09ca50dab02c6070c0a4b9ab01c8df1101051e053813c8283051c0028140ac03178c3065231a4960fec91855ff865e0c8c5aa4ccf97b6333c1b98d0caac70dc46084bd397a6558aafec7eb0fc2348aafdcbdf2bf3347c28f8d14abef35e46c0851f181157d66a48cfb06ea2fb2af9c5ff0d053a262d98e8885b304b416c55438c5a550aab6c7e72ad955fe10f957ea9471c24a51555f8fca557a9fcc66727f137fe01a8dfe89231d5c24853198e224c6277bc5ef1ded39763ad8e5c870315741c044bf8ab212fa073c09501cd11762ae845ca8eb51dca3a53cf87364f3a0adc15f02b554b6a969384998333041958331195d3306660832319fd56d634595b4abe317f43008d451a7e14745f755ef84d209748aa537784464dda429d5ef10a626caaf7d5ef135a138c53f55ef89d2136c4b345df8bbe170c30655ed84da21b445255eb8bbe19daaf4c18b10860e8aaf3c2010a25579648188b2abc744dc13091e2a2b3003405d4feb9fd609ac12f9158abc303b473a55df8bd20952abec27d2af95776659832916d9576e65a832916dd4eae895825f20294dfe30e937f12a51a163f593ab0d095726ae494ba9b17568c3f682211b1624e2ae8c155009d4246ae8909121e157660418b6eabaf0ba418f55d5abaa099c12e8feeabab409412f9132aba7418c1308fe8aba33edc9828fe0a123097c135930521213cae08f8f2a9ffb4c147fe5553a0024c147e4515faaa6457c12f906eaaa709ac1308fee8bcf179c2318676aaa3554caa853cdab924f32ae7c083031557367df83f31f91572e20083f5247157269df95a29cf3028473c4feb9fd6098483455c784be424289ac26704be44d29b2c05b26c93ede7db82611f915716ae28340950726c454184dd1529505e72f941729f9571618582feab8316c49275131a2625704134825d1fd95706ae09022a263099c135825f2261570e2d885b70b7a4882ae0c2611fc556fe7ad911aab7b1a9436855bb915e4a1c20d4fe1a00209847f055b98d461b4289fd13f206a09847f2513f84be09ac89f55b78bfe4f02adac5df2b6716fc306512fa03e097c89755ad86de56b2a9dc7eb2a75445e1a082e5280143c6135825f222d05ee878817b235956c601e8fd4ab5f00f45db55438b6a4bda606cc0d2a8554b63f5952ca7831fb49e093d0a9035204a2455ad8326320a66dc1950326336a048c32d0121550eaac95428e4b1fa439283aaab5717ec34355a9845208845bd55a78452289611089ac9337266c51255a5832a14742aa54bb8fda0eaa4cdc99b066652eaad1c7ed0d095686a1b92bcab3f0fd485d559d82a60c02acdc7eb2841566627484eb19f5565e11492c78fde15d496393c6ab2b1b8439d55938fda1a04ac8d3bf2799563e5f684e916293036aac822104362c725e9cc0d06e20dd45e94c0d99da0dbc606558d826a12ca9d9c27d03420e0c1b44cf38e96064c67952918e92065428f850099e74ecc3c04c13a90a4a449eb4a25944a26d25ebcc1306e20dd45eb4c1398260dbc679554f8b8a13ea3e9d58515d502a63ea87d30c460a24aa780a90425562e27592548e4b377c392558982a6077aa39c15328e54a4e3ee84e92525561e37a9358ab0b2ae455d837315b1497e92f93d6ab0707e42bc556d8fd255b2ac0c0e301c2310255cc37106ea2ae2abfc221042e2aeaabec37d06d155ee28d8bdcaaf3194c2d34105820a15caabbc47715920ccc553551185a254441b3532180b64c82abacad706ea2adaab9c3f52461222e29a888aaae304ac256556fa1720fec860499ba9760c9c4cd556d8fba347aab5d1b923960fcc8d64a2594be0c94512538d8a424e32ab4c2830161559e6fd88a8aa9f02acaa74f9f9f3e102aab2c7e9074d558e5ef8cd306e6347a183c15f060d2f461b88bd0aac31adc16f4c6398c631caaafc7e70fd2346aaaec0f100e1556e24784d2aab308a410e82231625555e6428c7f0a3631f2aaad5070961554eaa983fd080640a2aa9d1e307fe40d2aa8d1fb23be1004818554f8c460a22aa6cdf9265d552e2f383e6aa9303c40b68070aa7f1624a9f55479a462f841b98cd4a94b2f9428e8d18a65f52949975545a45649141fd90608e53514c394554396da085c5ef55058d6e5412aa0c7e90fda))))) (q (q (q (ReplayFast.packedGroup 6 0x185c2538f848c2f0db428c87770f3e316c11e8c1e841f0a6c105820f03fa08145d68ecf0c2e3954173944a8c2f2eb476795231ee633647c286171e0e06dc090829b0416083c0fe8205007a051441d89412b723e5c5ac944a99b32eb4767820b041e1f0c0fe8205073e1f44a2e8cd91e0e0b949d24cd9a8ba3e5c5d68ecf2a463dcc44e805d19b23e443ba84a71caa2f2e3518bca99b3336444e845100b93366a2e8f97175a3b3ca918f73113a017470f84a71caa00dc76e883910c24a925e5c5bb007a53b43684bad8c2e0b0c44e805d28c633647c281fd0c2e3c1ca568eb1068e0e7410283a11caa076c0db8bcb1759336644e805d095639ac01981371f0a07f43e185790c2e3c1ca568eb1068e0b0c3e5839d1f2e0bec3cf8777064233646768b630fde0622735cf8503fa185c783829b0416083c102825d1dda0bd47cb86a5254a16ec73554ada95a00e41468e1ea95b0e841ce8e831eba0a3ca568f909bcf026c6f354ad8c2e3c1c161889d00ba3bec7c29463a8ba129c17f545d913a129402e4617853607f4102820b041e185c178944b84ba3bb230bc297052a387c72a803d07423e4495d85b710c6217c411892505163ac404c92cd0c2e02f29d2ceed0e7a25629aac2971e0d124e2b1944a834f069c2498510a5eb0df46df410d8b7a3b32083c10703ce043295cc7e5114a229c4a489332c5e1c9a880c39902be204a7bcc20106cd3d2e3f181950a3e320a79ec0e322013cde07193a50d553c962b993d90a053c7e19892bc9e3308f4070866112be50440854efd8e0e1d02779c4e70ae9251e37a9443128e58ea0c4c1891dbf0884a2e4ed382465962762d46301753a9611a829c9cff16d42d785b9249d390e01c82392a0602e2706c33125e9370e5d2832f1a4132b62c9858b0c150dde2cc85910c150b2e11a961e859337e477b931884eb0e7c0b4935502f31c1c18d409f8b86178c307405d853655e404f8efd05160a5414b8ea51c1a3cdc95d930510b6221413a8f3d00ba097476f82f11c86047c11e817880bb09d479e809f1dfa0a5470682971e6e4aec42d85b705163a9430d803905360e741cf8ec52a3e4ae478f83b30d46097c02e4275813e3bf4abc829b05e639fa04fd57905360e741d0809f1d4a3a0c147828d1e323cdc70686190b6e4aeca7a803927ba218c3b1877510463cf47bc80c11c8606c41b982f505de32b47698ede813f0a6c13a83471d8a027c79e8b591cfd027e13a83471d8a027c01c839f073a547c78f9579254a218c41d8edd1c860b9c0948edf1e963c9213ad579073a0e7c13a8ec52a3e027c78f803905920b9c1bb8e4310c620ec76e42c99cfe0a6a13ac29b1cfe09d4abc83a10596248c1bb8039006638341648dc30532044417a8f3705823cf430d86792cad0dde1cf8239254a52b41bb8f3c85972214779857d0b0a08e400282ce84eb0a6c42d9285110a097476f8ef30b0a0b3c165800d047a09d2779c885250a55e4999827b0592003417a8ef3059d55e614d94e11cfd4ae608e839d073e547c16d82eb1e3e04847214bcb85360e741cf823d17953e8e2308f689ef300dc0d980c09e970e741cf82db05de4ae479e869f2ced3cbe1ce839f05ce0b6a779c6a51e793b4e1828ec49d2b08841128aae91b7199c46d4e63aaf21e72713c61b0c753786a2a95088787158c2b2968c8227389c08984451e5d044e0898de11e9616f41e1411380823b4c713855f0aca044c7bc4e3f9cc612b2713ce2700723b4c34d85651d2a37842af8e3e9d2b3bcc7d185bb1c4e00e4769825f1d2a1794b518f2f1e960f0e49a83c2ad4b0a5c22956a38b862352779ce2700723b4c12f82671d2a3bcc7c4c5e50d364b8a7bcc69b08f13d2e2b1856508020fd409e968d1e953b4e09e8261028e3e8c76994ef0e2e3e22769c6a50d463b4c7988f78ad431a8c244569f9dee03f4b25569d8e0a133ab4dc69b0e815a6637186d70b4d5a362f183e6835706acb465697abca1492b4ac48b0a2110a6b4585a708521452b49c6b30d6a364a6efc1ad0ebe0d9a390cddf0e415a4649192ccad1f49ecb33568d834e00aa620c2bb188153eeb4584950b4e10942874495892a1c24a2c463d884a53ea196c32d0c79032e0d680caad171d5c3ad85a6ab7316ec3bb95b8ace316e4b3856898bc21c242d35687855e3bdab42c2bb1ded59d62ae85592ce95a0e01d9667119a0f12b40c039254959fe2ae85590142187420e565dacd65974b36567d8fee58e2b3dc7f92c710236032808cacf3011c964528d92464a32b3bc71b29dd59d645f88bb11a222bc20b80030789599e2ae85592ccd59ce24e8e1aace30f149ca966f8d4615642ad8482916315642ad86a32cda22c4241566d8ab2155c3b98522acd715742ac861908291b6e2ae855b0db559a647984eeaccf026c20b5665836a59844588524acc706d429256618ab2156c0908484acbf105cb2ed2871201596e02a83d8acb31abc16656178aa6585a20dc6190835595e3ba85b30c69580e0769602a70708a49c15655873e1c1c3ec463d89d618f2b29c7ed2c4d592e037964aaca30e343d1564f8c0e18142d3517ba2f645fc1fd8ff6ac9b2cec03e8acaac9717bc1f55303a0aa3f2480085bb0072254c9818238ac93020c0408aa6ac8f1c3426a54c989d65322a77c5bb29dd4036806900b07e24022b22c07d1629) (ReplayFast.packedGroup 6 0x23548e543818952114a0f1c221065e52ea0b3c0a10c3a56ea065c7c50f39008682e83b70776279c1cd802114ca032c0b38a551482518c1c389c5043a55a4ab1846b03c60e0423a8a45149e296c28e87eb29624634524815909a10e1e0108a650196195caad4381804229940f18a4f0196063c0ca819b138a28ac2a9838729b1078e29d933a82cf032c01093bb14c9032e82e82c10042299432589850a9a4cecaa38471149e02cc52a82271482518c06c89c5032a14742b7836d0f461ba4500402182ce032c52a8021138a146428d947682cf00844e2854f02ce18b40658a550fc241744f395470166078c084898483c7008406689c482cf032c52a87e100422714a25905d13ce0e6cab181672802293c28d8381293e297ca088a49097e1dec4ad8913119215cc2b681e3097a140225fc167004227141da83bb0d8a12d40a98a0087031f842ab83b5077621644aa877b0d8a12b2084c0e1044e04242b94167804251d2065d05d13ce032cab484711342296c3ef81670c5a11cc4c294bd126e20bca028a4082cf00844e2854901b2551a065c9a1043e032a010d4e314aa008410c80cb88e62612010c0cb1526297c3ee944b2ac641744f3839b293e538c52a8381123a225c1a882c3123e064cab483b90776204c0ac950f1492059c50c84bf149e14bc28787c500420c7a25fd05d13ce0e6c5498a5f293e1f74a25956329c629541c0891f0196064cab488132a1e292448d88c9076e147c28084bf098e150491543818aba55e2065c0cb042e2682065d5b928960eec1dc8a2b0196293c28f81951526297c3ee949f20ba279c1cd95630ab2246c464850127b6237c48f95691026543c1c08a48aa1f0564a8755b9a9c62954abcc4671489512e1dc83bb0e96512aa71d5631526297c3ee949f20ba279c1cd83b90776155c10e852129c615c448589131236510ca255563a0ba279c330866714b611a452254e389d22682549d569152629543f09563149e538ca318a40a9c75044524905d13ce0e6ca718161134155a682e89e701c203b44c2846b1489558e1da83bb0a6a280437284ac952706c44eec541283127464e88a9313b9417615d905caab70ed41dc80cf0aa6114aaa3c3b50772114a9cbc7e501c6197c2fe9396aa1f0edc1dd84d0aa1b0584a81c4dd283553d613595c6a95b457c7f58779227d51762d0858f076a0eec257945d09592a4e5498a9ca83300a41da8019077612bc25686e502ad2a4e28e8a92a6770ee41dd9274951f4ceca424a35951e28d41b9941893a3274428f8521151d27464ea851b13a1527e1db83bb0dee1bd450c84d71491417615e905ca8ef500452754758a9e2712a32c2d105f5518e27389a0a8bb054c37654118e0a514a82ed411148a296c32f898501c6417453287df28ba32a4520545d843e2682a01c373178d41761dc83bb20ba293c3a9853b0a1d41769a389852806296ca088a450cbe038ca2e8a550fea41749f388e11062042c10c92b31389417652d858f0b2e0eec2a38a410c1a17fc83484f520b9517611387eb021620b44178911126e4d2c34385190bfa297c36f950ca82319d4a08544b94561d240658a4ea8230edc1dc80fd08c9503e10081f903b5500e4c2807d134150060d19476a40f0fec90353dd983a5044a1e47a581fa1e921f7c70706320fbca5453d986ea2ee29e4d50f17714ee65ec8d012753304c66653a5a92223da9c7c33728054dc69b884eb09ca2d0a9b8cc7f09d22cea9aac38326e106a60d49568a60f0dc45e352738a4208749c752718a6a51d230fc61f0c421f6292fc6550c8e169a7cbc7f10e8133c63f0852124bd2f56aa38f9717aa0dd46784f9786de558a62bcc57168a0c946394f918e0a556a36ec7cd0f7e1d0236ac6d50dba169a7c5c7bd09a53e1670a803b28c93dce383831e9ebb0bc40ab4df5868e37d413d4f078e0a134a76ec27d057109060ca824087030e6c1c093f89d9f087428e85729d631ffca7e4e89a70a243c462949e9cd717fc3f584e7277139569d492de9c3f089ca07492f8ef624bc3404ced8e22500266cc4612c95319e741828b06cd316eb3488c0983f16542c6860897971a6c3084bc98bca23525d6c46107d52eae939841a96b34f240834941864a572230bc63b24e24c721d0c19306e60702120c21d0a3a4c1c9ec8500841f0904783861716b23ac404c820f007225044318823017204041d094e51f1525064a092bb1f212d66120828b1e0d25061209354841f0904783820f052e3e42107c2411e0e083c30bc2951c3d083e2db820f073a090478381b10722185c3b193dc8c2f0e741d0861b0c323ac47418f5c8483227402e81fd040a0db430b8e5504822d644a081b7094a3e125acc4a503b525064a0836d041e1f2c1ce87c303fa0e845d58bbb16b215e43d08bc30c5a193411487ef18c61984a104b59913a017425282409283090444e805d094a185c72a836d041e0e740fe82051f0a076c0db8bb88483185c72a820f073a0e7c1d08f97007a16ec5ac823910b62184432892b12823e443ba8e8918ce284c62d8c1f1ee6548c767811f0d4a0d1c120494196b20a644a04b598c2e39547cb836d113a01743e587c30ec61e7c5e584991ee5250630b8e5506da083c1ce81fd040a2f2470f4617913a017425586168483090475846179f2e083c1cf889d00ba0a6c3e587c30742)) (q (ReplayFast.packedGroup 6 0x50c2073c32701ce061cb0b89b8830f039c0f289e3064e27944f987ed046e086c4ef836f07160bfc17d813706420e9c454884d030e4d8a0f2c237046a0e149af41878a32039c193961481cf277c4fb89e5077226e41ba821b064e27cc11b83b503ca22a4453884d1266039c17f82fb026e3de44f8818713c629544f7851f1309061e4f2837504361fb40c981bb01663a94233862d296a27aa073c9f7077226e41da832713e60df44f180e705e2264c4f2821b03ca22944a487ed046e08cc0c389e119da0cdc4f6802913e9061e4f2821b03ca228444a93d706a21d2c0c988a3127e22a442688a5111a0dd43f68971058a0b1c0af8187027625740e0878124a20264704934910ee1bf44058247061125764f283750a4206d44f8846713d63cf4239897a830f279410d81e511522134452884126c6061c28c851f13de12c424589ed09c227a2073c9e504360794450889506a2064c454884d114a210445583750fda0e544b8823704660bf4778813713e206ec23389eb1326157432f94430dde0c644f082c502be060c0fa803301cd0ed64f2823704660c844c98333064a0ed44fa43b993be0c9c11b838920b10c9e4f2918d13ee0c9c1ba8371137246bc4f1432793e646344ef89f70d8a27943f68327137246bc1c489e322721d2c3be895d115654a411b832102a60be21dac87313c10c9e8c689f70d8a279419389ef076a4c2a193c9e513e646344ef89f70d8a1fb452a89e30e960c9c1dc43b592ba22ac729432794aa278c3a589e504361fb41ca852113e2119c37289eb13ea157432f83b513c21bdc1938859114207921dac9e5072a08dc1198ced13da1bd442c88a1076a264a985c51f126d46be11b823507061c8a8c6d18d233b0e2c4ef518d846a0b0406891818cae0a728a1c087227d44e611a862d01b20a7282ec21f00fa060a82cc15305fd411e8a1825f20713e3e2a084b09de314843f0895d046e0dd472988a9109a3bc409b82fd0d8a24dc3bf89ef0e96278c52ac1ad14a93bc61ba8521043a0084778855513c627bc0c78a549ef3148410e8137046a0bc44f281e5115221340108ef113c651344f74ecd8fd2532a4cdc5fd1c09226610b83510a422264338891302fe266a476c3cf11b223b422f87b31f1d38161148c758cbe28d226bc4dd09ad2a766a48bed0a3e34f254cc7030be12a4e63f871d18d12a2e023808a950f1f8ca6d83a49503148438e4a7585160daa537c97f145b02045164a6b8bb64d92532c98f010229da52fc37318ed296e10e821b04322b9252ac237046a1d7c1b54a4f843608644c04a498d2e0a72522c5210f01290648c83a2946b1fb4a984a0f9fca44e41fa91369417282c81483fb23c5282e1fa83f32069210e1108843135528062dc83c493cf0fec8d549d5a0320fcc81149d187ea10048de49cd88ca11e24dac7f12b2926be2009180934b0e540ca8e0493431c1c18e499b8fc215c24cbc755070a4d3a4b3c7c50f3d0cb63f285fb0659168611094ba8b3b0c9c95e4597a07e41241f990688b1f153425a44d782c226aa1ddc22727110ee6a6d8e52876f0df416882f8876b0ccc47b43878e924c2a014c5fd2c7500861b9936080330e1c01483b500320edc1dc83bb1342008426b945309a250443de87c503f215e42878a0b095a12bc2c781570dd20bd44e8899b282e46ba2c7c3bb13420ed425781530042504423b858f09d2265a2c7c3b70776008426881f91342514c3de8579076a12b42c78a9d0dd2283a2c7c9a107760ed401083b709a207e4a2987bd0af226bca088a99095a135c257925b026e1b141dc87c50a1e08042d0858f0ec61f74a2e89d10dda275417b821706ce28d2010c9a113ce269454080210a965334a2e40219342279c4d280210b3a165c2c785a112ce00a41da801907720eec4e684ad095e50640ab8a870dd20bd417b82ef06662a2c1ba9199233a462c8d18869233d26964d08a012832269427184e114e926964da84df134928064d08a411402152ca2e4a41a99e29145074a2b86ea3d2a167c6af059d28065208a98938b1f8ca6549a18a82268450089c5134128663f6868693432684a0885411416269453784e914e9282ea088a0b09ce13ac54c4a0ba82226bc27289b4934326845158a869343282c4d049dd913a40a24d0c9a113ba2a02505c545143229145054a19950216842c7859d0b2e28645434a4582a61b949a84a4189c626ba515c5a10b1e16742cb8541150228662748966940b2284a5d4a01935e138453747718ee258624f3c9a1138b137426c89a4934316842c7859d0b2e259c2738a6a821b22bc0864985843606540df49378e921f8c3bf491f8136187413d491da9220d4244bc2070fb121a602085bd10d231d2439c70706310b3e0918347059e21cc98e477ba50e22bc766472383420d8a2d2d2852d2115be40d928702c914be9ec93c8898f12a4a6c4387898e04641c344c7a68e0e1e2c783b50b2e0edc1c388d524a912f61688319062e1f147bc43878b1e165c1c385a5097a235425fc26b04be455225ec4bf2ba50e1e1c384bd097e09a483144bf8b1e165c46a44bd876e411c1dd84d714d641642638a05203e0cdc01089a514ea08843f4940c870f0edc1dd84d714d628141da8267070e0cdc01089a514ea08840b087e90dea0eac4528841129226aca388722870f099c2c7859704d6) (q (ReplayFast.packedGroup 6 0x7942338a7c83cb086c07380ed0cce0e6c11b82332892117447081591156079418b443d94c2086c0738233047a0c8c89d83a311424bb49cd8a7d087a107c548443d8a3a119c54d443b81ce08dc11a8a5506ca0d8c79e8745031e068421d8a61144e2a444ed8323043608f421e844d10ea140a226c0e711f623fc43f88ab27364af4a5d8a7d153611b4550443d81ce10ec79e8a27047a08dc11a83630342276c52a8a91068a113414e8663142221d421e8237046a0d141198505222a440436282ff094e226a30bc61d0c2d21d6073829f0a3a2a6c427c473109711c41604663846608d488791410a0b4c742db9285251911361a2843b1e7a289c11a840f01ce08f41198299089a443c843891f2639113621d8f3d144e08dc11a83630342276c14c840f01ce08f41198505210206e44279115104611344318e5f2221141621d8a61046e28441a28f3d144e0a6420780e7047a0c8c119931d0c3a028443b88230a0a213c8419085212a3a3417a90748a0b0d1498e928510b621d4444843b1e7a289c14c80e7047a08dc11992a524fe00e4841443b846e08d41b181a11e7a039c4259139047a10ec4e083230a0a08dc11a836506c606844e087e30cc629544e78f3d227208040fb818f0f761d143e2892f0a0211ec4af83ab114a2234a6084d31395257e112811512f1198e07388fb11fe21fc455939b257a0eac4e489d3044a11bc4bc4505846e08d41b181a110963cf489c843b13820c8c0738a55047a07dc0c783650f761d141a2829d086226ec11b8233046a1414841908121164514842861d014221d49428e8d1112216c83a82f5212a49fc952450581ce273c11b8233046a247c01c89c32226448404c93330afa198c74b8e430a0a257c44188fe938700e41198235263a026c4979115089a44444e18e5e925f3de44e7491f90ee208c427c03921a510ee0738237046a0d8c0d0884b1e7a44e411e83650e8a29541a283751496147c4279119053a247c21d8237046608d449790832102422c8a2861d01424a14746885b20ea397c2539088925f0dd407380390c9e434c52b88230cc21f7c4318d95254a24ba8a2c233046a420498e908aa1a7039c14f8233046a193c16081011d2602f404d9112923f08d41ba8a551496147c073823706c6068479e9139047a0d141199115211e434c04c8039228a216c43192851046247c99992e10cc623ec43f895f01794516119908f0072397c95291450956457288cc299087b0d1411b8233046a449c88c915b087a453430e80a1263a3a3494290d710b6129c72f9148909f29541ba8a4b0a3e3cf411b823506c6068489c862d0eea0a74880884f01a2293a880c233046a445488d84a511372274888484f8c3608d4316829d01660d1411b82330b6e213c8929129094a447c72f885b250a4c7421e9120909f29545258559046e08d41b1818f06ca1d141a280e7231a140447f884f037a3a3401e811f01ca08e4880889aa31b1abca748e96a273285c1ba89bc9097039c89c823d109544e611b823506c606841b287451e7a295450b8a1d137a086c28f8f4b1de250c2425c34514aa08dc11a836506c60684119910f03ee063c3dd80e7109627044e787e306460e9445488a111924bb49cd8f7912c24f6a7bcc5190a3615e44e9484b8466212c7bc9140a0b3086ca184f79846622742219136909708dc11a836303ee0d943dd8a5510961464290851f0af22a32425ca55046e08d41b1862d053a02cc0c7884b14961f8cb14484b846608dc11a83630c5a0a74059801f002e3d2c7bc884b04ce3ede9568fe49ef302cc0c781c1042e2672425c0b31e9608d411b83630402063c1b287450f8a212c423888d11ea53042808a4708f6134a79ec237046608d41b283630f8a4ec2778c62d1d4b02cc14e49f7846608d412f910e93eb16442cc860c93e7237c9fc41e586420e8a073c0e7057607924f8c5990d36182a4f7c5fd0d0d214e2a6960c8b3f168c11b85910b3e08cc2cc8ced05960cdc42942cb846e08cc67685a30b22167c2cc887310a507964f780e703ca0b2c23c49ef857a039a4f6c6e92ca127ae28e942293d31bbc18f49e58fc62f1c9f28a3314aa2a324f1ca51133a137452349e181c6532a4efc9d306de28ca4dcc98112fe0dbc4bc42cb88e60b2a4c9c5ff130b08841978a3492e317ec9e043a7844a52ea165c0e708e2150416583a712e215e24bdc6010bfe2a7a4b8c237046608d40fc81fb288d0b2e16585910b32183400b801f011608cc1a09130859716442cc860d274607ec16586dd27fa2576372833890170cc42fe8a348b4b08cc1dcd4f51f6d0ed6842825f1f710e9e11b8233046a1ef43df831f04120ae21a9d4cf0685091e197963483cb03f433a82ca830f197cad140e781ce061c23889f0830f0d4c12389b901ce279411a87ef030e27dc0f287f30c9a278c14e80b32b5a146428e87a10ea627ba0c3c9e50fde0d4c12389b9043608dc11a83750a42061c4f18a5506ca27bc3a28f4b286202cc3168ea4830f0d4c4f282471372086c0c380b32b590d4e1a9919d13ed0d4e073836d048e26e433c89e513be0df44f183b513e214843a581930fc6086c72995ad286222844518895127e0e9c1a943b588e2039a1d3d2510b4a3822123c0e7048e0c9e06c864f1d49091e1c489de830f039c4f28ea50c5a19344fb83710e96) (ReplayFast.packedGroup 6 0x3840f3845d12f1079e07381030cc64f1c454884d0542039407480e103ce06ee1198237223a04243b182350cae0a748a080b301a2186c2db81bb12da18ec08f803d124a200a331c557046e08cc08480e707360a7c11a87810582193414e80b31052198c423821d1022056418f854d28ad211e11b823319da27044e5934d09ba2642331c847114213fc33148298212039c14f82370b321464a2b87a329521ba45ce47818212195c3c047838cc24f323c0c2bf0aae0424073839b046e16441198599046a0a740598111227e182c4398707087a4b8c18f87a302b21464408884711420704331d3c713810a9e18f851928ad040e0818a51087604240738235057e19344c0829d01664f742348a428207040c11b823502124d7c07382a706de274c21d82bf0c9a26e414e80b327ba11a44e442a7854e10ee21d8108854f0afc11a801f002e27dc0458ff4820708dc11a810926be28cc11b823502124d7c22e8a2901ce0a7c1608237046a04249af80e712fe03844df821d0c9a0a740598663054e08f450a874d115220bc51681028e9b08dc11992bd1e3e0c844398a388cc7039c4bf80e1110220bc537810288bb042415f843b8cae11721c3c8a7126622a441780e7046a568c7788c9a84f71d143a4874b29fd061e9e396191315042613d810908761d340d88e110f020afc073845d0c5a061c5148a570cc21f7c331851f070d198e080866314a2148410e8cf119e64f2c1bc80371ad6235a0c3c45d0c5a039c14f8187109e394c451893f1142225410d87e30762039c5198a9513ca1d2c1a893d70cc2564c28f877d0d4a18741bc85f70bea507a0c3ce53114e24cc451893f0fc608d452285210e921d2c51b8a31030e258429a91768f0310ec3a681b11c2209ec0738a61057e1174550862d1dd11d3613d80d10e9a21fc4ed474d84f6034421d87811c221d34a3989fc8e9b0dc43a6478184f616442cc8e290466141608c913e887b569c5288223133909ee21d80e7053e08d416083270c9e0a74059827b1382276c3c089be84f7039c13d898f01c210ec5308a4f053e0b0419382350c9e0a740598e11087a040c41688a71d0e26da21eca6504f710ec073829f05820c9c708823304f610f40398504887b039c4c080e11452064c527829f046a0b04327829d0166040c4148849127e213c3c1427b949e10ec073829f05820c9c11a864f053a02cc70881091ca63d2c454882f087a25fc070810313ee1874050837924ee09ea21ece5311422254454882f109a3d2c52783b101ce10f40c9847106a24f5c29081bb01420de44c5811f11a20384081807900ea200a43ac1150539042633181088a0b1a6c89f41e5857e27d2084c43b03ca04242828a9b06e228ca282c1091c22039c14f85050a3221d416080cd29b2068c43b837110ff51cc50848779476146c5184875864e3842282c109046a141415f8a490fde08a407380b310ea0dc49fd897e90eb039c9fd898e8a0b0424073829f0582384406684370a0a1d36a3989fa8a0b0dc45488a110fde08a41b8874d27ee23fc47a88ab121625142b8859f144d04267088a6114a21f8428289fd021251ca21bc1a30a7a53620f2c1e5087610dc53089c11452294443a850581ce0a7c28c851b1496068c193850490eb29843f0874b01ce0a7c119823502120a743168bc712b623249fb8a4b034614e489e94d904c20b0434a91fe8213039c05980cd0212260221bc1e5087610dc51d89db1536508c9e388a7126622843f780e7046a146443a80b3053a21dc31682bf297a2a8243ac7ef0aae039c1cd8237046608d443a9259210e426484e823d05460d3c51389e910b121d63f780e7019a3b9c4c7443783ca10ec21b80d90166039c4df80d10f0325a44bc443783ca1f8c43a88a71266039c11a829d0c5a10dc32794bd13ad10de11a829d0fc621d4451893f0f02146411b823324b2077c43b94d9086e0c5c18f870702a60d0a21bc1a301ce08cc43f823d086d21fe50f851b143921de11a829d01ce0a7c00f8233002e0b0434a914290eb0ea49e38a248f031f8c0f2843b01ce08d443b87810c5a0a7405994231466274c066887490ef1d2ca118a328a0b536416041e58876039c0d88e1103ca198c28281ed032628a45198e530a424d3445488a111462134976893f10ee1ec4156823d142a167c4fd48778fc608dc11a90590efe18b4362829d0166063409b88768a0b10ec0d88e1103ca198c28288a912b6394c528878310922434a424505887606c470881e50cc621342828895114225547298783846a28a4528874b0fc23be47788a448a0b244c21d81b11c2207943318505290a2942282c84d046e08d472988a3127e141451985211df215540598137053a18b43c186c510ef0bfc4fd45059ca6228c49f93d701ce1d2c3f1884d046a10f429085050efa18b414e80b301a221d64b4898a8a0b10f42908773141a1b1410d80e7046e08d417f82fb026e06ec059829d0c9e141454a823d0546564c50f85fd066e2a5a331c47101ce0a7cb0d4505846610de89d8437113a44da22ec0e7053e08d4226d289053910f672988a3127e1f8c0c98235260e3bc464141e5887606c47088a6114760794a118a9b08e22984a118a9b01ce2a8423393d114fa22a446f944883cb064c530821b046e08cc21e8a2719da2a240f28a9b258e136453b41e594c2)))) (q (q (ReplayFast.packedGroup 6 0x8f4003823304ca44c43c082a305420e2c1c4837d057e0c84073839b046e08cc4238ced066e21dc523899d14c2297422e827b0ab60584abf87dd2b0d21de003836d01ce24641d188a9105e21fc43b898f14ca242243fc0e712ee268c040890890ef1f8c1238989130e25e496a898c908f266450b8a2712fa1f8c12345918b22166446a4809846e40448388fdb209616dc352811f075e4d9221ec297000d0dde11b8233066e21ca132c01f002e0afc045410382060994073829f109509962398103846608dc4048ced06ee0c840738103148e294442382bf14ae1fac4ce843d13c60584a0d857504ca3952423c377020608cc11b880919da29444c0822701ce03845238321133a278c03e816118ca062a081c37702062024119823719da0c84003836d01ce10f41d188a9105e211c4bb825f1211211e073884700fa2422423c00706da262c4c484dd2b2d040e404800706ee0c841b680e7057e0d0c21e85dd0746056445389330206565c4d68a950cca099424a4103846608dc4048ced057e2a0c003836d06ee0c8421e83a3114e24cc07384950bfe040c5364829800e0db4acb8a95152e54a440cc5fd2571202619c837781ce08f44fc8237046621cc04382bf06ee200e08c9130810f08dc1198017003e021c898859110e627c23d5c295000d1e0611982350e9b43c47f04665844257a2331cced068118d610288968bbb08dc1198f7283cf08740f341bb8b1a06ea2cec225075514c6198899a892b198450c443b80760f021c3c2231de50d3e1118e6a869b165424a434b8ea64a9a193c2252ca50b1e26c88da83371c040cd42c58e12066a153c2291d290a963f795fc84e704a479740f580320a7c07380f480af156402b4271911612da082c2270209079e3f0938c83771654a82419b8b2a51ba0c3c55b1125042610b92928207268c26e8a68800f001c08180cd021208d48c0410382060c9c003c0e7053e001c0c382c0800f04249dd8006830f11c4003410381ce0a7c16040e58fea14c2003c0e5000e08dc11a810926be27f4528810314ae039c32b829d016603444dc81871031039611a8109230208dc11a810926be001c4ef810301ca039c059819b06de28dc4fd866101a226e414c83871032167428c960b1471066e08a8007046e08d4084935f1376039c08189d70cc2277c05980e513720a641c388190b3a1464b0589d8820703940038237046a04249af864d057e0a744dc80b30206277c0738945022322a44178c9a820708d4084864d053a19e40728007020608dc9af876301ce08cc52889c114520d1c11e91270c72248c494928710ca397c88f8439089e4484892851d06f1039611b823502124d7c073839b04660394088843b0c9a0afc50b89c108ba260467680e1148e27f4414859f03360cdc4ce8a5d02c254920cdc109046e53cc17c82fb0952515a088ca5101cb001c0818237046a04249af80e7073608cc4ef8557054e1fbc0728111137e26f44eb834b0cc226ec2cf93851216245c42c88ab0dde52fc95e4111846e08d4084935f000e277c07287ef054e039c1b78a15146e27ec330859f022218b4a104111846e08d4084935f000e0dbc4fd859f13be0a7408881878a325832088c0b301ce28dc11b82331032393c4dc8321022221cc1bb913081cb04243268237046603944de88291376167c7278321066221cc4ec40e5846a04243268007046e4d7c1b78a1513f620a43a6859f1c71001e11b823502124d7c0cd81e7000e28544de8a170fde10ec3f9864d053a02ccad685190a3a1e843a98a1c800f079c1538103046e08d4084935f000e26fc0c38a2901ce08f407393c70c6a22a40f680e101d2039442681ba830f08dc11a810926be26fc0f3810301ce08cc3d586610cce0a8c51b8a2f0c9a0afc514829d030e02cc454884d12c2160489d841f1461001e0f382a70aae040c084876301ce0e6c11b823304e60b1488e834d058e09c43308665054a0d3c9e388a903ea057c4d8864d228216dc31d88091252001ca75434f94ae08cc08487630c9a25cc2ee914084e308dc11982c5223a040c1a680e704e6079c1538557073609c41a782ad110207d40af899c869f042432b823301ce040c07681090ec608d414e91410b6e18ec4918929250e219473c8e5f227610e489b4271846e08cc162911d058e040c1a7834d01ce09c413981e70aae0e6c3f793c70c6a22a445080e101d2213442c86fd0cc645042db81e7054e040c0848763101206ec4b746638cae042231ad3c725de0ab22eec5b710110b1611e80e6854f08a410e89c083cf066c50f810301ce08dc11a810926be28cc13881e7054e09cc4ba8763003e08cc00b8299047a44748a082c7058a3edc2db80e7047a09ac019823910b6217c3fe8587124a03a402a86650dfa18d473a88830bb90a9e0738233047a421a0f3c109046a02cc8c041c18e0e581a0cdc19b14a2274c11b823319da29fc2ad821b046a04249af8a330326039c32b829d016603444c580e1038222a4b0c83a30fd20c844398a9683830424073839b046e08cc42681f503820564153419b846e08d4084935f03ce063c22e8657053a02cc06893c7115220bc33189bf12f2066c60e89cf1c3a2722331c18f046e08d4084935f032606544bf8a31183a3874517445d9452064c4e041e781ce198c07081e708ba26020f3c0e70cc6) (ReplayFast.packedGroup 6 0x1464258496f84c204f24b6cac3157e146c560489b91362fca4b5c4dd09ce34ea4b4c28b0571257e11d8eca92b716e49b6938092ab11447ca43939f363b442dd803d023e1a941c949518ee61ddc78849478f921f045a949459ec213d47ba492f82c2535a48fce3f096d23fe2a686df2625236e06c81de91372f445ec4649a85e2c441b88b128c8319043248108912f195cb0548938c8619441d9488f9dee37e2445cd2709ba2dd2444c6a50b661dd430d86d112764a144428df4910716e43b992c3078d059e0b394fc8cd319a40b584d090ff1c1439e48778fd61a1a423c51f0da920a63308a34901f08341088070900714f40d1880280db01b465b4809835a1d7c1be9478819f08ac067854f08ba0762401c22b270d1eae48b88ab2c591e0611d93430bca051a07dc0fb00551c262a687a28dab06549c981c511ed19b6113938a8cd3133c6fc870905bd199615e8e828c6f16642f285e300e200aa2eec52d0af207e4a4545a7843e01fc2d2d3a72b55168e1c781de8033006436a459f8032497a2c8c0192d31141e00c94fa89e300647314429803210a226bc0192d1511be00c9688835700640d5445d8032328221ec0192c090ece00c963e86ef0064a05433b8032593a195c0190cd90a8e00c895085430064a5b419d8032067213dc0192669031600c80c484cb0064334423f80324c0211bc01925cd08d600c926683cb0064934402b803200aa084c0190b4d040e2a7947e81d305843f79502810f1af42838496803f25ac3b98821104a24ac49486d10b0a21c200bc007010e007c181801700530bcc19c4017803e0c0c0438341003e0c0c0438007002e0e2419c4017810e001c14a8103046e009c1198017005203a40848f5d219904263898007004e08cc00b94f100723d7483a40e9810e001c08180270466005c7ae90d88053007c0438321000e0a5414b810301ce08dc1198235021244a484a9163223600a401e92bb1cda047c04c815f10b6385479a88e3229606d48ae849922a2455c1d994f702fa1ff4a6084bb01d2203c44741098e26001c14a8297020608dc11982350116420c893910b006e186c44e93df29de447c3b986a3224a1264891408b807a53c2014c237046644a484a8f2b22c5007e014808b000e0a540818233052e424c01c8237224e021c389801f002e53c48b18735256e457a045c233000e021c081802901160a54013801703ca042483a8157071e0754847823f212a1dcc508423f800e0a54043801f002e1cd495b85a48213040c1198237000e0a54014808701160ce42ee815919da04dc0848a09047e26520f2c029000e021c081808b067217740ac8233046e33b4190836d004e005c4fe8a09132a08841d188a5108208fc0f2813702ae135ca678a0c847f040c003836d010e27f419082330e6a08fc332826b22a908fe2708a0283cb040c04380290116039c003836d13fa0c844ca822107462284976939b140e08cc11b833919da1c4c01c92bb10b62214943841903ca3b4ca7885a3004e08cc8a8914f083e125a0f2d2bb10c6208c01c800706da039c11b8233046a442c0f28e930cc23252045c007052a0a5c1bb808a8053001c0438295020608fc014834309e20bc4084423f8206021c0038297000e0d0c27882f1047d00a604383210052001c52e8265114222544548233046e288c6768a850ab6039c1cd8039068626cc1c5838906fa058411092bb1546276451c886303264f5c41181f501c23a4a132c00706da54a41d18a9f044a0afc4c64029800e021c14a8297020600a419d808b85e20bcc11f82a1021100a60038087052a0a5c08180e7053e00a4160867901160bc4179823f03ca042611b8233210641d40849094847f08dc119912721ae458c084c11f0212252a0f2c237046608d42db92bb10b6217c4428925259a442cadf90ca82131a94718408b8686021a014c2bf046608dc6768007010e0c84081836d01ce0d0c1c5838906fa08fc08487e9074a2294450894925da4e6c2378a7b14f200a44d34087800e0a5c0818233011607940438265226616dc14a908501ce0a7c95d885f124a0b04119823504f64432132c32b06462972043c08704c9022e11b823310e6022c132c265142e0cbc4cc42a18b6e00e400389f925760e2c1c4837d10c6217c51389bd142e285441189251ca6228444a93d70c6e039c14f827b058109961198007052a0a5c08180e7053e08d48869085226616dc13281012576217c160892504f719e49664265800e0a541199085052e44cc150827a8117001c14a8297020608cc11a808b04ca4434842913300723a4c150c82310c64aea13dc233007208d4749910c84cb022c191898103cb08cc0f288028117040400f8017011608cc2c89130847f039c52b8a611452267452e8a470cc21f942fe855b128d0426119823719da039c1cd859f1052295c53089c1133a29745238a510cc21f9413d855b0dea4dcc084410384ca164421e81030f56039c11e829f000e08dc00f82330b320e2416081192262457c3c085a505e20bcc04c92530542285c51e8ced066e0fb411f42a181ce1e041518007046644c417982f1047a0a8419b801f0b3208cc11b80e7047a1e0415182a119da0fb4003836d047e29c453989c70bfa4f0211fc7810c36039c11f897b04be2022150c00706da286c4de95b7144109962c8810301ce)) (q (ReplayFast.packedGroup 6 0x157c1038211041a07fc0168eed265e1cf437294d303a503e625d81451cde53da053c55f0ac64cba016c3c3005a03e4053818083b72de45bd851b1701029e00787cf041a0c743e0855f0ac64cbc39e94d30dca076c053825d1d01076e2af81d38ac2555a0c0c0f903a605fc0c093a11b45074e07c855f0f9e003c2b1932f29a61f0439e86e526d1051e22284ae811f0afc04740f9805a097474840d58d2a1842053c4a30956496c2b183f11cfa3b1c791830509763152016c5e511aa170406a400f805a08ec00785d101f204f2045c04502ad016653a8390801f016401687c10f9e022c09b9527014e051c09e8739001e254428c87c90f82157c2b1856108ee555c63d8c7f18fa1e7c26d851d1c46074c5de4147805a03e605385e511aa035628c858d0b86247a053c23b1f12051a045c059005a1464053813d01f200b42f2855f0ac615841e4935d0c1a1c4c39a808b01aa555c9b484e109ce323a06ac5190f921f04a4e408b8a3212c47988f9b1cb2022c76840a781aa00b411d87c10abe158c3e785f3014e1ce49978e3681ab0164016823b046614643e487c10abe1f3c2b0806303b604f40a3873901aa12dc1e58a8b019e555c23b879b0c9657c206ac1ff0a3200b40ed813d00c6081c75e80d5270e2a2a0edc3dd01f33e2425b40d5805a018c11d85f3014e3af41fb8a8b088a11d41c94059805a08cc0ed8763071a130c06a83cb07924d7409e80f90aca018c54580cf00b20fdc7cd84430ee63e522b2c7630a32157c2b181ff040e254499780591f3607643b9895481f3076c1c6802d0ec603541e4935d027a054ca93895100b1035601684c30ac6159407c85190abe158425b891f02a6549c2c6932f07aa01649ae958b01a9130e11d87d70f921f043c081470dd6183a1c6c02d0f821b943e787390bca076c28c838d096e247c178858d24fa1b421c6c02d0f821b943e787390bca076c11987c9079218341c682f105ce128436886c30c810e36372893d101e076c372802d0f821f3c39c83372732110c1c6851903fe1d8c10383f90bb50e366f987731bd9076e01685190f921f043e781db05e60bc425b83c909861e6c325838d0b9e11462f2860c871b076c178851905e612dc3e087c909861e6c228838d0c960f24016855f0ac24d7409e839307ee57c42b58568872704f42af85612be20e4a261c1db05e2146417984b707920f2c01684c326ba18cc09e826b1d6e376a261c1db05e2146417984b703fe081c40784c3110524a66a4896b1701220e2af85630ac201641ea892909ce35ca407c71305e2146417984b7088a0e4a0edc51903fe081c4a38945110604dc0db81db101e2fca441c519128e220c28c894702a6256c01680592a4e25be44e8f2907f2371a4adc153128a14644a38059101e06e44b784451c4525461fb83fb1bb5251628c894712de3c2249ec5190ac61584aaa82fe910725bc72c480f8ac615945fd8c048da314644a88d9c8c172c5c215402d8c1604f401686c98e6a2f2a305c02d04c2029a2edc059098711140ec447f9d7a158c2b28f291e2e100ca558dc6856b0ae41604145897616a206ac519123e1a7c7cd895b1e5101662af8561153a035428e851b17e500b6016847f00b205142df8519123e1654714402d898611fc15a83cd00b205142df8519002e176c047880f053210c4256891f1e6204ac2ca860b0e260844103828f016200ac016889d1e8253c476345db828a1a5402c44c3a5f211fe2218144872714642588f311cb2388c0da8392856b051422182b5113a3c5a15ac3c300b1051602c85630aca130c0a2968d1ead051626181450f821f2428c879b00b216ec2ed86d10786392c7a984a10ee63d147a486a3056a1b2449d893d250e238c492847f1e8613d420d800d2d4111fe23f8dc91d551b462b185652d1a3c5a2edc4c300b2158c2b285db0ee65a347a945db8b764e0445a892b077a130c02c85190bb612b42b185651e625a3476445db8b7656f2261c145128a25dc26183af0a32247c34f86d10bb63a7473e804111051b462dd897927023cec368893b0b0e186430d8f1d08fe3aa24bcc5bb2585130e0a28945075e14647518fb31e82176caa19381115e247c34f84c292ef05144bc89771cd125e60a287731cce25de0a28945075e146448f869f12ee550c3b98ea31e82176c9c088af0987161c30c861b098525de28c8145128a247c34f855f0ac63ecc79d8f950eee01041f88f1126120bc47234945928a399c2508f811f2a12ec4bb842d1af925162db87c10f9214643cd89451cd23e6c2508f83097625dc27a842d1ee125de2af85630ac234cc6b484e7171d25161d785610aca1dcc4b78e911cb2176c2508f750d4625dc6b0894508fe4d0475949778ac615846b6842d128925be2af856312de25ce6b9896b172d25be2af89291a9213745c049298abe159426c83cf1acd18ce15a855f0ac6353c6bb84d91b050ad62b182b509ca136c69d42b58abe158c6b984df1a9105160a285b70b763eca0a2c2b50c663cc476d811f007a08e4431883b1f36050c0a2817d036a37cc71a80d1011d18ce09b8972856b04dc28c82b508f612c215ac03d00b225bc3b98977056a1b4c2c287130c2219e431994eb125125de01e94ec92df00f44b786a529de1c4c5e5496f8ac6158476c95071f0101664b7805892eb1b442c2880492e7) (q (ReplayFast.packedGroup 6 0x11e023808c94770cd41988b388f3b0e741094019800e00643ce4a398e720bcc36e4a378dbe58c2092c125025e12ca519d117068528c619a832f17c528be19a832f19fd28b61d78a6a94531b941f74a278fee1ce43e887f70e7259f43e28562944b592c1f38d8d298d288e676964b1bf12886997954d2c9633b2043c0870965287e3248b22943b01c422e4a1b96da566468e4a1989ca2dc24dfc70b063526ee4df89ba8c4318843b04a178e160c7a50ac62b021126562f2806b132928463f28726941b1f9c3ee8d8094173054290851b180d271e3e687bf0e790f0e1ce83930786271a0a6c14d005528268e4817d204127f63e289fc940f0ecc39c4a038a4255ea163cb4d16d22c941638b6693fb18ac38549fba4da2e945be84e5173d27e6a8f84b493ef04b444149f18ebe4a72328c6510c861c2a1b5c1a5042604b41b549e98aca52224f2c00f07d9278e035825293bf08ac0ec47958f161e524edc70b0725273e4e795cd0802567a4ecc31d063e0b941a149d7a0ca486c2009248936b1c1c19b89b493a711fc12c49cfa16242dc1fd8fbc93970c4c1c9466983c219a24e4c621138f1d64084449389261c3408449c3aade3f124e0c223155126fe9958fb502fe3f123cac795072526f62a6845293774cac7dc49b9a1461c5c85349b7ac964952387c70f21ea3f6c1fa90f88e1f1c3c20083f31fad1c3e7ea83fb21dd1c2e387870b0211145626b81ab0a2919be14f80e70ce619bc2c893fc93674ddc1c349b18e5a1ccc1c9499b88060fdc7df471f89b64972261c4c319f51c6e80a919907fe468238cc99b0e32480c38d91fa8e331c6438f91fc935f49ac7b6904307e641324d6d17b135a26bc7fc49ad87e60fd480049a787661cea4c6ca0b131a476a4d1d0c12a0242ca4cdd1a9234a1c5c8d049998fe21e724cac25908ba08d410949918f8a1eec39d498fab8a0d0a4c6d1eb080240aa4c5c78d0ac9262699b8e92930f08ac0d081d8930310d416e816912b525fe11b879a92fb25bc431497ba6e211da4bcc2012c8d25de142862a92e7135c28747ab8f56547a4b7c0371076208c9c8495faa3e0bf24adc9a1063a178430449558ee656ba4a8c7350c1e0d0c1a085e12bad251e01c8fa4928b23cc276493d8e0a516249dc93b09c2136458e8ba306ea2db249dc93b127a0dd44b9493d96d230a4688834f1a1d24ee58c8bff17660d3c600491f824206cc01b92cb017d23ae1aa835b0539220e26d82de907b30ac68395e11965203e2708d728fb31a3ca5947d78c4a10aa11fc8ff047d1f3eaf683aa8283026c0da803701824b140a0436186c20a223e4c09b02251f0693187ab8d12541a3c0c1ab084e02c23b3c2bf0c211bae290851b17d51b560d2802a8da340c41fa91e88d9f5204a4246c389ce5682360c7ab1f551afe07b80ef08f11ae611180831d1111be23787288c7b122c31e46938d261ac62df96008c9716f49c040f581ea0ae2035c06b00ce084a320c1350d823d32319d4c702d2125a30fc0e30cbe32a2036c21308ba0f02007c00f00d9176e007861e84eb003c13a45d1801e2d022b5c00f2c4515a600786b88acb003c3584563801e58922b0c00f2ca9157e0078de289b7003c35f44cb801e5252097c00f025d11fe007934288eb003c97d423f801e08fa1f5c00f25290f0e00792b48783003c9474125801e04921c9c00f0fb1084e00782128187003c35c80c2860b0ecc39e4211801e01b41f5420d801a001405e42078b5e0f120ffc47d0df2132a0e9c23d2c05050ea8d8d94827b06cc7214113a57600e4a8d40a789b2139c59f400fa742003a02bc5950b1a1832007c00f022604f402b81431b8d015e09e8ddb014e003c08983bd03a637cc38d8207093a015a0e9c041027a029c6ed81ff001e044c24d8dd7078222e441e876703a5050e252813d1bb6050c6f94207827a37cc0ff8dd70d4608320ffc13d014e0c843e0855f0ac61f3c6ed932f040e1d0209ec267014f029c09e8ddb0066003c08981ff0b7a112422383c51c4639b47ca41ff801e07fc089413d9bb6003c0898207027a10040ffc4411e51029e05381fe840f081c182420d9b8e010410841ff88ea07fc0a194171b8d015e36281ff0286371c02083c1116a24ac45788851172361c6d184b308f6083435283930422015c73b41438b76003c08984a70932368c6eb803d0d4604840a184870976373478683c312be04f20a1c1210d4623ac471883d1276050c6b886ce83ff07fc1038dc683ff0ef40ff4475801e044c6f984a51b8e505c0ffc3f103fd0f76157829c814f0f743e087cf08ea029c39c86e508fe2cea23ac47507ba003c08985630a9e153426d871d0985136e007855f0ac6158469a8d3d17da352425d86d519f5130e67b84dd16c911fe2af856318f6137463f447587860f7410394171e2d0f76007811307f211040ff43938b724daa1c6cadd15722bd2182c3c312de07fc7a442119b8e4c246f9420d8ac615846d895071bad07fe0ff813d078637341ff8f16840f003c220811283ff0ff423f41d38952368a07cc3f901f106060089428801f0604007402d98de31c428d8c76801f00b40078211041a1f042af856303fe081c3e78741265e3bb20c0c02d04d204f2044d28711c60222016c00f042208340ff8207078600b47768ee503020fe49d08db883031f3c00787c10ac6) (ReplayFast.packedGroup 6 0x55d456449e7a362279c80b4d9f8076367a786c209149d071e0a581c7001e00aa261c4c3157f2afc27384d916d13bf634d8efd0e853c268d8826b202d3bf634d8ef9057a3bf474a8471265d3bf63fb86dd264a158452e4e9f9d3e472c80f840123591b6636c86e7021116762a1960c822304442ce4ef98d3644c274fce9f2362100c80b4e9f87fa0ffc8114e9d90e62cd26c7c5b71b1e08e25f1cb5b066a19225b1c2fb1d3e0c025a0ce9d1682405a368c6d123bd287e55c8bec8787005c1ce83c30f8a099426d83648c93192450f8b7306de2d8a5ebd10d04be3fca5adcbd717c501ae00e806a8e2f470c38b91c4962f2d6c58b4ef38c4e1d82765d64b1d953bc62a187a29ddb100c81d438189560e02773c7c50e0209924f2c5e313c929fe53f8c689dcb3ee413590a69db7505c8d64ed98abe0422768ca61225d3b2e98c83e71b1a17ac18e4ec78cea3b1a3a1c7431d6f09a475b4ec9a4923e748324ec781fa0ae2035c01b035e01aa762c70b06310846235811b04213af6a54933e928b37e4755435b86b606ba369c8b50e2e2512366c6d30afe1b320a6c155029926e64dc90aa8cdb146ca62866d121607b447a93929d6f099c8314c518f8212b259acc5116720c8c59a4c51865e0ca46284eb380d64fba755d26125ba58aa754c51f16013a8e2f68b1a95db137457645eda546498426784d10bda4b7274ec3ff07e2406274bc70704893a5616482531dee09540b796469d231984acd4e8da0421dcc812413182620da250dc12d05c1286650c8a1a9ccf2f5473385fd17c53a1ea5d83ab2abe35fa630cc6106e2328a5f1cbe319ae0dcc6924c978e66159464b4e8199fe17f467e4e7d913a487a73cc89d243130a67d4834f02c230a273bcd230a36345a73acd0119f6146c67c4e6f9a6a34ec28d8d329bbf27c41458dde9cd72fb469e88471a9139a69ad8c849ccf2f542fe8bd69cc719bc15c4853ab02532a138c38b10a5049609282709cb3198432f8bb0992f1d844d84bc39786325c63888471945395672a90b5036e41e25f1cbd717c539560dc81b321e5393e6c1823883af08040eb48538cae214a725c73f093e5a72723c4d70a2538fe37284b693fb1f344fe4b3f8b124dd2096c12d167d38e63fc8efc9c6f0d0c19c87f91c6b1c1c39c4e31834614e44ef4dc39b8655aa711cad1154e13745664c91993e2d1426e8c909533093454c4e1d98fe56846344e1198fe2cec26e8c7a8f3b04c4096879d05b937d623b86010bfa32026f9d2c1267a52d26f6c61b1311378e1159354971f2e3c63449d38ac2274a6edc1292b19375e420905c9b9b189c31189b09b93158419c4c838e66320a51cc7cd0f7e28e26e1cdc323620fc48de4dc78a8a5622329c653134d370e1fb83fd2355360e0208d829b7b18042ff8d209b17352c5bf8d8b19fd36e63fc87388f3f1fc43cf4db183f611924edc39f13b52d6e197832316b5368e85f81b321fd0a8638382a09b3b38346e14d878b26162c3064d83807200f483c4d7d99fa56846a24d7783422a826b8c7c50f761ce26b6cd6d1d0525be0d9896e9adb377c0574087810e11d26b5d5f52b422f626b3c2e7096d35861ba8ccc99e717fc3008c0e99e3197c66741e79a46079c66a4ce1a62211fa65bc521174d3286385837699371f8c4f04c95a82e4862647c95324ee0de2641c72d0bb616420ebc1f903ad282e2b38a0a925f1374497435382a60d4a4d2c21b13492506110894093ef082c4fb46b989ce1ae22cdc7ed275d10fe01d843e8377166c0dd4a0d8fca28323adc21d254118f63ad863c98cb05ac7c8447f847611fa3b8c2190ee126962ac89a498ab046425f49418cc2250260ec7e5275930561d8937e980f1c44b0742a1a8da0a82602d2bf049a50d2600d44d2a0d099600b826497f7547c2594bd199462f1e638837517852ece6388b9d865e2d0a5c7c32f16752d4e18d946d046926fe66683731a010c5e4df8233062d2cc6198832f16612d1e5a3832f066a34721bbd46d06ed2d061fc91aa967f04c41094a97865e192454b4b239f4a515496b4b1794922dca54bc32f152e2d8a41acc71106a3182588cd4917da33ec9d28b1092af1f8ca16895696232fb49eb8cdc957f2db42708d0e95732c742708bfe93f327e417f4a5f94be3172551c1e509a528561b78ce084cb099450a4a19a6fa28645b24aa181560a220c3ccf7184e32bc67a87e10cce061a54fc4af025e0f4a043c087096d2a765de8a9b98d20dd46424a9786de287a54ac2c306a12a4613283928927124c1c94a89887a11d20f3c37303cd2a1644e91de95070d5c17285d094ff0cc423b4a7d865e56820a7c7c70f4105260a4814f005512fe25f95d294f74bb49cd4a79a82e40a253bc26704ba3f92539ca7314eb09a4133903494e74694135901494e33f4c12f90d094df40d41fb902a94d70a6c12f8dbc94d31b945034a65a25a405a3a1c7432395050e01c814294c3099c12e8fe894bb08ec12a847f853611fa3d4cd8d14b90fb677b85e30f520fb252ecef7298e0f9a447c88f19d928be5178b6506622dfa375ca9d0dd62fcc28e8d4294af58e424f8f0694ab06ac2884a51a06609ac8ff4a4f840202c411a4a4b80763b1421d41a586d20694441836494930ca465c4a47a04209ac8e84a45965a08f45aa4a43847a4e6a51dd171036a436a046ca3b08ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c14c822f0a8a0d4c0ef422f851e4e8432b812b045e179c14b8007109e195432385410eb21fe45344759aaa21d641748f6d113525e627584df16311d663ac889b8c922d6c5ea84eb0bf639e2427c12b0a82213a1afc30d061e0d7c31a8212909f0a5c1478657274204ac11785e72aa21c2c7b6889b2a9e1af49d1830b109e07ec731489b895a07841878db906851d6625b82e71ed918de44d8a1512f235822f3c5e70256195c3ac94cf0c6e1db63728a9c8c6f04ac31b87598bce04ac32b828f052e0a643ac876d1b8e0ba417a85411caa3db444d476da9124c7c73447598bce04ac32b828f052e0a6431687591b8e15043b64979868a0dcc44d492f99fa35341ba8bee90d309847f3476d864212dc1738f6d17aa19243b68e670d0520d632f8661199e39641ba8c428edb24e445585a1137e226a3acc5e70256195c2a08a9d045a297a35cd07104be4582342c26b1ecd179e095828f0bce08be2a0822e8c6f1fe414b87390e02001c381859e8bcf4e8414b85e7282e362a2f3d41723c512761308fce86cb127402742cfa5e234c20e8cab909ce136458c412b83a20b3c389865727420a5c14782990c5a0c843ac82bb0d0a0d9439a85bf0e6e1ac402b860d088e10c425684b71ce604ac35c947305ce055444e863700ba157c9888faf0bce24ec43446b9896e12b40958321067255246fc8f83092e1f04606944d0bce24ec41a45e78da2283c795825f29e240321b2c299052e0a3c9d08657059e07443ac82bb0d0a111c2f394730d721b9471f8d710eda0b9c1b245e786720a6414b828f27420b3c0e887590576046c08786570d0a111c23580070caa191c1d99551073e18b449787330dae320c2f389791e76318a2f3c39f1bf205c4447835f0bcd25e649d84be925f268c00383b3095a24bc081925925a524be1908c0d17a21db4a268feb07aa06e42738a0c90d32f543248bd32c8230a23b6c64917a6139c25f46858d0a16fc22846859dee046c0808007131a273c4d68e730d0a111c749882310c64a9479786e524aa0ce43728ef704760a6c1858df918c624ea342cef7139e08ec14d92e5190631b4008801d1ee206c40d981570e1d12d677b82532bbe019c23241d1859e195c9d08297051e0a64316832103a21cd42df86b10c1a11442238759095a12dc15d846b025621a419b947305ce05547b98c0d0c6e12d4afa8bd51136148434244b5896e04dc7a58a85208e1bac3b68faf136d0746167865727420a5c003828f053218b432a8647088e1d6415d846b0236293c372833728e612d40cd8faf29be167c0e889e30bde25e225ac3371ee61b9419084b5026e0b9c60680071ae2281c1b287db177257d45ea892f0d092ee65288a85136f130c4db892f8a422c544978be8949f0aec14b86572742297c527913e94bf39a4a3f8a9c949f3bdc434c321067237e443449b79a8a30e47748bec90d3384470e475988620a5c003828f08f20b047a68ec70f4a093458d93f30b3d1a1638e8cf10d091c2e2978a5f17711af692d81e1095d0b3e9d08297000e0a3c14c862d06861954323844708620b3c15d846b06821c2c52783210d7a1d5e1748d668d7b1844510831f136e325235cc89d2bc50b3e167847908620a3c7a642cf88f20d0c14c829728e610c422386470caa195c9d08007051e0e7c38587fb0c220b0476386750f4a0c2c1268393079a167c35e87590eae35f416783d510d22f4c35c8bd490d3477444e88691b1709ac8144d7d8c221bac7a98a50992b362c64a85fd1af918de1b182010c6d3e265d4852116412836ad08be11cb2566a07dca0d0fc21fac6c240f781ee03ea2f3c5db0bce0e4a7c1c00729b2054422e4f81a26e097c8144c019802498a631c00703be496492b8151298e0944036483598c620d4ad0959b0cc2305a7bcc7bf0be1259e3de896683a31bac7f541cb83a2072c1094f5d9fce09848204f5781620792365c5bb0d9608e26c5cc3d1a9619846c54e7d96e22ea41ba8b2093b7498412b89da92832cec60c8c8118d2250462942cf9eba0b3c73e84011ead0d7e109835f143508d611a831e9eeb16f42dd85b124453dce6808c3f1a9a330c4a08b8099c333849724f71939e3cbc4d680990b76390a117c5bf0c221fe42bc822f03f60b043ec860d0bca0ae27b6c36506c61eec0fb85789ec34c3c1604869a3de463c43491e29ebb40cc8f0840123fd0b3e82d900f20663ffc16790529eaf464c8be9215059e484250aca151a010e36324808300fa0e327a9ce67282e487a7a6cf31058127e64fc94ba89271ef42494f4ba3f240cc53191e0966f2cdc5a4837116713d266308c709e8b17f43414f438bfa4b7a7a0c1a30a213cf61739512939b10c44e647cda08a097c8a544938f8a1f342494f3b83be4ce47204f35844e50fa4fcd3bf0d0512d617f84b5180227e272ad4171ca91f463e287cd0fa2124a3cec79d05bd3cc676392610f493cbe94d95cb241a0fec9114f2ba0720fe48f646379d860d8c1018636979b04a42e849e786522f324eac6b710e5268e4d189d51f920ff47de49d587fe100c85b49d193ce27444ea4f17a04e0ffc8da4b419682407c78b91ac9e531dcc2944f23881e1e92655d34523b21ddc8e94b4b96960cbc1948caa96972d741918b4a9e3f0d747794ee78e063b9a527c2092ba2293a78ec61b1b1d3c5e1fa91b89e23) (ReplayFast.packedGroup 6 0xcc45ae4eeb8b062cd24b9c7c50f7a11fc4b94bad84be458a4fec4eb20c5274e11d93188c7709bc14e4553a64a1b744e944938926133a166cf0d13fa0c72106c553059a444c133826b22da08348c2455382323fea166c11904be3fea106c115057e1794971918705764cfc181830b22ca04647fd909b0d4a04042a9885b10c62214411820d059918e677e86108aa716ec01982388a7f01bc5d6452b8bca1a54ad944f78bc62352262c4c520e241141fe9066898b13141ff84012495131691184032439121e3a5837324e508beb0b89ed0cae08bc1c7876303623e5477791cd1dd646b42da80d9214600ec7be8553237e47240ef84a30a7e471c70a843f115e22e445a88b322de238c4128905124a02bc06080bf0a5214ac31d863908c20034a6184f70fd6161432d91b91216121c26288589f2b03647ca4b5996b20e9a7cad6170cae10f41c7854b0aa2515c92c81df1f2e128c269932e9efb026c7609455281127b64f68657071e584436f808c93db154432b89ec92cf3c247be8ee4856b0a3415a40cb8f7a032a21ec38f0aa208bc21e86df2c22259c7ca94d2887b10f4308422f888a08bc2559616887b154421e464d8c9a3f9221ec64d0fe60e3c00387a1087a2f2a7f2c38f2c213f8628687a49faf170c22846d98c561b626c1cd83259d3f5623380ae9db357949674a1d800e28724f8d50928aa389a4c5d3a308f11c5671a83388d1706b44f882d9042507760ec82f103b90d7e1af879c8b1316342c487148c7f1fcc2e087850c7e1a2c4c58ed89f9f0784a6a94829f7f47c43b991f2962318dc588938327713cae2658f2a9b2f24440f793c28deb088427186f50666365a7dbc16109c2573a7dac21f00fe13ac3f483332c7a532a476c0e3258223b44134e9d9d3a02327d9c38928e538b601d8e2d2811247648e8e529f53564424a4f9d892a4efc9e341e783ce2f823dfc4e12769053e3df814e975b178c5d646998e6e1a643084f9b8a664eda2eec52d091617742bc87c527d93e56326812a9f230f8426a4e7987fe39e2601c4e118053dce1cc8395195d39e61f8904a92e70c4c12a453b8c9e25ca1add26113c60804b1542d39ee60fdc201904e815304541a08e7905fe0b4c168830d061e11cc15f829d0576043c08d80a9042602ac3fd87a32c2e14ec1ad4f83ab1e2fc273cc32105ca0d0408a846b08e6288415f8ac31cf20afc2398ac3020210b43cb4f7995861e5a7b9d23907f241c27b8c5ff1b091ea677b87a89edb2cec63f8c852aae4de463d4941857e25027b3c9fd063d3d5e58a837516c93d4e1fc84032451368e7a9907b1b453d4e87590ad036a47e27a5ccfd17de34fc5158d4c8f2f49243cb90c09cd711ec73586eb0e393cee846825f1f893cbe5f88be909c62c52795ca1b063d3c7e26d8f1f07253ba62a689bd937a0d2c3eb879a9d87172c50347978f9248f2322c26904ce410231ac7970c890d86ad08ca2815702ac31a862706c133ce6798bf10bfa2fba2dec5bd25ed3a4e119806f00553a061358fdc9393001c4e44e7faa7e52ca733cd492b2e3402523c3451d5d1e463c88a4693972fb4acb8bd88b5b0adc4e545ab9cfe16ac91185b3244116ae2d585ad2449398e36f87089cab14d421384529c23362c6a34def91fe534a6f1c70b227d36be6d794f11bdd182e47f96068a1b2c6c15c8ec72a95021e39a8086826710bc1e940ad826602b4286860a9baf31cc38e8c9e9b8f17b47f5435b81560d6a6dec4750c212b0e56195a11af936e62fd92b89afb36f47404ac39b1635f45614d8b8c0217f46a241d39a0e32cc0e98c2a803f16cc00f4a6f94de100c1fc91ea9afb17fc6a349c18cf64cb2153c2a71381359e1538d67043e2b926b3c2a713822db26b0cae315ca146c5754a0394065292506c4250211123e011848f154519a66fc86689383089c4e04883941a220a0abc1c902ad33c62a684b68147028c07f4ce7a18a09ac7e3491992322c4a667c5570ab615746a94c95963258aa641c38906850c6e383831a98c71ef47bc46d58e96339a1b1c3631d861b5262fc07d16852a66aff95dc8f23099c13490688ca73c344d046458c8a1e4432946738ce62a62150c33705412a0e3dd8a8298531fac9cf40fb8ace03ea602c0cd1bc52ee63f5943e932b08cc4ca49818d6e26024a8c5c112a126ce27389b289e3001c2784b5b980a4c62541c7c7150500663f880189663196c32e8586963308041048f5684f30264a84932904f12b6e06c947281d7004c075414b82a2052c015413185be04c416e404f81ae013a18dcf0d0635287692b9259143a0772561cd7f2b4234823e8c7bd0fa12ae65988c2e9517505c8cc49c993920da2534c7bd2b05297e0f084b08e2f1c5c8df47d38fa6561456d836f1585293e5d38b1f06ea2dba50fc7ed0756091c45281ef1bad25ce221812a83a3074450f8be909ba2c52031c063151512d693087a5096906ae4b9851104a206aa50ad23120cd0d561aa8390941f0c3c1ab8392941b0e7416d45a38b461c2a4dfd00d23220fd48ca49b787e6402a3d4cced0f510736256889b092d071e0e681c68ad71e143c6856a913755c425b484f836a06e487647598a8212da2a4c22d0a9251fa319c7f9140d179e2ca95070c65034e06380d30055168e0249497106e049c1b1435398be31a41b78bbc845f15442d1412b8256)) (q (ReplayFast.packedGroup 6 0xa2c23f86d88bb759e4b259130867b515c2f885da854707d42388473002e0a8c160431992f23cba0fac54703ea195cb0441f58cae151c19e9313063207d419c94d083eb151c3fa879b0f46152c3aa836d069611cc6278f7304362b2c5de8c7d18d22cec629847719b61564ab2815f115207d4071846718f10cf62a387f50f3611c43d18755079211cc00b897f0c2a4c4c38b884b0ba205a419e89d890970a2c7b0433d849a0b0218cc65708e6005c19e83cb0a8e4c4c3fa879b0eaa0f244bf87170c2a1d4418c40859fba02147e54319802e0d0c18c824d10950c6665083190046174238bc3c9002e151c3fa847112c6110c30581f906961e6c4bf85e50bc6015cb158755298e39042f38f8e871f300c590433d867a0ce42a38657262653445e5433d8a8e1fd432b879b0ea2403414a828b079211cc00b854b0ec61c5c1c7863306790e3e00b89a718b211dc1c789b920ee425c85390a9007a17ec78e49b99372474c0da90e6871f2c341c78fb5156d26e69ef861b14751c5e2a387f50f361d441e48473002e152c3b1804d01d6060425093530c6604fc19e8c5908ee119c2168717137253241f48039176e3b224f1cacb18f231a4a998c8080bb01744f140a980ba02a240ac05d1029176e02e85da81e70174079412580ba04922b5c05d0ad5369602e8f2a89270174249455380ba154a345c05d0d150d7e02e835e86b701741ad4d9980ba3c7a2d6c05d0b59283e02e8a0e810f01740434c9780ba36f2024c05d0091072e02e81ca979b01745e64c0b80ba325a50dc05d1435084602e821093cb01744f2406b80ba01aa096c05d02592a7e02e8dcc9513017454449e980ba2a7a3cac05d0f2926c602e89e8932b01744ca49a980ba26c211fc05d047d01b602e806c81870174061400f80ba003a2e8c05d0ba115a602e85688acb01742b2456380ba158a2e3c05d0b8d157e02e855e825f0174097447580ba11d21f5c05d07d50f0602e83c0872701741c9421380ba084a055c313055e02aa3e3c9a90f8d30061c8839e91874ed41e7963311852fde20f87a49697522c24595e694e301946e7421d8a420874a4292eb074129ae10f940494c72c5c1b98b4a93573f3412f909492a30cccab249198aee12da41bc70529151d3e51b86df0ea61d3c0e647d58b8a08cc35b954f02121e143c6847e8f9754dc60b46d1883e119234ac44109611a06368868107f20fc48144681a3b60ffc815439f8d2a01cc1cf90ed0d0243a453887c38d363f5a340c6810d2b4e847e9468194c643aa31dc5c32c0104ae09590ed073f4e841358fd282574e8422186950256437c1338fd2873b1b94ace42ab809a20da14dc363065e0d8c11082bf2a7a52ec453893311424bb44528841057654dc3f68a9d01a219841b6829b0bfe020c0c5868103de18b431d82aa86c72d241ba8b0c8537139c2398bd0841f0a141418ca08417001c14680d706c503e638580f880bb01745fb805d1b49081676f89aa83fb3e0ca578c0b163901763e181fd1802545c15f8daf0af2082c6cc8205123253840ee805d0b86183414d823b12a218443e5851329ce0e743ea8443096228dc1cf8a6b041e18da6d7d4e71bd1366602e849f1232545c6cc9523057e539c14d861124a61c4c12f8dae9b33128402e4c01888201725e7c3b10136366248cc44500b9086e10d957f12310e7e1cf82f1067120e6606952c903f2f3c75948178bca3af240ac55f0e8118a63348c00827f1f44551400b805e100c0be800a810b06d4835400b827e0214004800b0c5202e209fc817102a20e440f9159027d02a615f861101513e46773873896231bac5884031806e00c2743d03120ce1dd4832420fa6222f4c324847509ce083a057c45308d202ba018c031007e3ef24bac7750b6625d26b5c5b500a5359eb228abc93df1ddc8824347868e185a4f1c31113c51e861e6954c8f031984156471f8fca27ba311c3371341173e98985ce8bb7042411b85db0f410096012878084e709cc38f41578c46055a5dcc5b525ad123e07e8fe086d70e741b54015802a123a386c70d1f212a466b382a78ace0a9a541c7cb15051fce00b823b05361fcc54849cb9ad6272a4edc2271771168e1b685a293034af474341c78b8226020d5c2330355012602481c68f8f08cc4ed41a5873a06923c0c01b0f0113f63a4851b09f9184e0d18539002e184c70c841f08ce11a46a687c71e82069c6a287e108d611ec245900f15e634dc2328227079a50cc5be500f83f63a6407b500d8a8e5852805c33705913ffe6cb94988437085c10c821b15513fa6691852117c13f9e7658df89fbf3f7c3f387e919f53f7e6a387ef19fd018e7ef8063282e43da7efd10300c643dc1ff8fe680c7018c9d08fdf0b863ffc12f845121b1018e7f48fdf02323fa47ef910904c2018c86c4fffa7423f7c34d8fe984d64422021c04325913f9e9d08fde9f2b10bc3d24bdb87c25a72286c51f17b501a658d8ec700d21432505ca0b2bed3aa62908ea89efb0d1c13b4cab8fee1cf207cd1a123164054895919f01f2466a02ec89d00b918fe65591a923461dcc8d3438f8c7e31dc1c78bba8c7f0e2c1c48be480a700ec029456b8b8a18fc2b546d58daa2a1a26dd2d70136542a0abc2b32bd5049e093815686bf136c1af4eef85f212ac17d4cd7940657ea5aecb5d065e0cd466b4b5d96c2) (q (ReplayFast.packedGroup 6 0xcac0ec83e11b610f1e0528d39045a07640d180350ab2156c699849f1f164aca121c1b7006a129405281b1021a396c01b842d1ec6599c94b8348814b04342168441078e110421684431cb63994726966711a623a4479890505220e7c01a85c90ab2156c2ab849f0a46394472b87630486120c2768e3d0d3e1c4c05243c7806a127c17781b51eee3d8cb4796608487156412188e711a210b4b338e4c85df15742ab8be708ce2fb2149c5c109ed0a462ac855703721de429341b7836e0a42028c55d0ab616e41ec8dc500a254720dbc1b705264e846e24293836e00d434d826704be3b8473d85e525c50a460db8f33052209ac6e242919e660984a938e7a836f12ac01a410d806a04346fb81b70956383a0dbc10d1bee00d42ac83c71c260a4c70d8291036e0bbc701880d29f906de1e38e13036e0a441498e1b077a04346fb80350aba15642ad94fd115e4a1c4718243090612147018585001a3abc35e841d29aa4a8c70b84611aa10f1e1e388bb115e23044748e2107e204346fb80350ab2156c2518e1b090612142bf800507890f1e0868df713b201546fe95271b350a4671083fd07fe38ac6cd804105210a4e0868df7094600d20dbc10d1bee059e254803482471abc0918d88821b38841e38e2f0526383c01f810d1c4a04dc01a85590ab6155c25786b5093222b445a88f3120a13bc27681670a4a05fc3898763036e381ca4482f31c15126614984991c1d0f1e1498e0f007e156c2ab83c7116a23cc710869309de12661fe84991c551a4e710817d2742366a24cc2931c1e00fc1ff83f11b360a44709420787fa081a149c035093e386cb3088e711a210b470b967f1c02240c2528e250ab2155c29281b71c1659ac1498e2e85233e8c70b897d0d2638ba086c447085e38bc4be8e16806b1b4c483897f1c5e00d408682911c361264712965d085a385a148c10d0ab21b4c48382911bee4a7c47388d10da625fc4838e2f006a10b4b358e1685231b4c4bf89071c5e00d408682911c36129c4588e249403156c2ab817d07f2316c2dc4907888a00d22dcc55d0ab6596a148c4a1006b2d5c4838c4f006a300c2dc8433052116e64838c4f16ae00d4601897f18a63e82148c10d0b724b3c45a8905115e4a1c4bf85590aae28042918f6b0eee59fc78782911d75313e086897f1e72241c796965d1e361b4c2198e0e96af241c369897f021a2d5c7078f391e5a59742198f1a96af313c483897f16ae3e840208c5392fa10cc7b14b5792fe2d5c08680411401313e4838041180528062dc8a00980704342dc86d312fe38bc7128a019db259b24bed5392cd5241e369897f021a11242178e2f1c1e385cb3588d3250e23a445792ab1bee59bcb394865836a25f44a546d390ca0434369803b0b6639b496748658da604345008907085a1104601813710c9300e5008907085a300c2508e4c90cb3d8c726966d10ca252a601c90714021b4c0868c031eb259bc47389032cda11047b14c03885a241e5008f1b0da6241c086408b81163712483c42f1e5a59b46d6890694031b4c2ae84191b5a235a4ecc55d0ab64c823bdc09b0aba1564b2f89d88da725fc3698f39085a3dac04d897f0da63ce4086855d0ab2105c46988e9120a59bc7bf84a11cca276424c8fa08da725fc08685b900763e4c369877b1f4e3dac5008f511f4628ec6f58f7f07fe59c2500c97f021a0fc450088af117601545abd3a11bd528ee2ae85591f46178c2308deb07ce0ffc2458d2893db122c66746d38ab6155c36949d98ab2155cb31477b8ef6599a4dcc7d129351ffe1fe8f868db71ffc36d46d387fa1b4c500497f853225fc086486590ca241a4bfc28f0862110c4bf889d1c1d25fe01c889d1d4e3c6c4bf92a482cf15642ab8522821b059c7d884431e7e10c47b7844b1c66599c943810c92ff4ac4b3f453f807616d41e241679372276479f81671eaa0fd4758805482cf059c71989d91e7e26e42db897f2d06097c1358f6f1d4214fc7d6497f9372276479f83ff1f3101562ae855b00aa0fd41ec416793b23cfc4dc8559051a3afc7cc83ff02ce25fa4ecc9d91f5a170c4dc825f17923a824f3c69b0c75276613589b9a74237c24bfc4331edd117e46c88f508be1ec4280482b80fe29ac415818492f32cd40bc808c805b046401640cd852e077a016c0cd005a3ecc59a402d92f20aec19089a7011a1c1c016897f08e626e24bfc22b057e207c40b8057241500b621b89a712f20aec4f680cd04560c84239897f14e6153c0818791166e0cbc01649b997662e3c19082c9014e1d0a4bfc2bf0bca56cc4bf829c934f03347d9497f84560afc40f8d871aed083604c809b041925e60668fb3064208ac15f8e9d011a153c4d0820928fe286c02b913090972e041978d008f37192454b89e68f330afcaed82bf065e0c8c5ab43e987d20f9c2b181a126211c5e92a86d98db20ff473c46d98db20fe41fb90408db33bb490443e9801e0fa22f8c07f043e243c4888841105a062c0f78a6a8bb711ec948456b80ae1c04655447f9266166a19ec9d106a5001e3cc80070ad50a8e39a861083eb07d415184710dbe1842151c2a30dd207d2151c1f50dbe11c432b81f5079211cc2a387f508ce1114216857903f60a8c1a1833c886b0fa41f3801d086a531a19ec565002e176c160833d055e11fc14e433d802e25a419e447f8f12) (ReplayFast.packedGroup 6 0x2942ae84030116019478d846116e9022e02a817d0ab6155cb3488d280cb59ac0798f3880ab011444e808b113a06da028c5c10bc61822004c55b0aae54d4a7e4001814a01140008f27019a233c45e89d900a20242000c045086603cc00088bf11a200241f88f932cd63d7a004c8bb115e002445f88d10aba1564b3a857d082900267718f6a80030114219855d0ab2156c02a89d900ca0fc41ec83d7001200042bd83c5115e4a1c20b8dd111223a12003c0070f0a0faa079c29900890336022844b08663ce4b358f1a8123391473d8a0101210296222804480a3276473d8051008a0fe4048c8911b89022e2228e4480cb01146ec88911d1d0116048842f0122011403280cd1cae022c1fe83f107fe39847248fa31b41022e052808b0aba156412140a5808a03340488065021a10c47328e15115e22ec0528e4900aa4e846d040a5806a011406680a51cc21704048846128f65a342f1834d141902960328045019a395c048808b0aba156c1fe80a51c9204742308d26819b022c066811d008a022c06680f308e2119c032810d0f6a15742ad8bf51a4e340c09f8d54819b022c2388467019a0244032810d0f6a15742ac8fd51a5234146ae812b027f06cc0da87ff278104ae032810d1c2a22d448285590aae149421f8eb4819b02440958431021a019401d85590aae3e847c98fa7019a5a5c103412b812201942ac855708623e847c980cd0a4a240448288e3116a59844568f7f07e228ec7a840a580ca16bc086803b07e61b6c1e24091821a0244b339287115e192c032409181220114032810d0ab2155c7b18e4d036a149448288b50c9502462a0808b8ab2155c0458d3d0aba356c3da81e903e61eb423584690121022e29a80a50cf2022c0228065021a15742ac855b0aae11a45fc864f019a04ac70a8d9f115e161447184831ca206d47bb412b814a11a44f640a5825611ac052412b80ca0ef423c841f08a6022c3da81e903e61eb42ab8167025604fc5f68ac1195230220b3c065077a107cb52412b808a0434781812b0ef63c2a09fc045021a06cc0dc8e5a819b01140868e65036a3e82052c04500ca0ef44f684ae8117011404584470199022e2a7808b08d611a403283bd0f6a15640f481f30f5a155c229841f1a7a02466bc8ca91601022e04585590aae15746ad8ccf008a01941de842f091612ba045c5590aae15746ad81a3199e14f4b4a40458122022c02280350f6a156c2ab84a909461a2493a850f0a223d043e282012916333c5ff8d7319ca11ac234838106e62bf46b7862d2c3a343a048c08b008a00d42ae85590aae356c2358469070235e401a85590aae2c04251855b1ad24a8c6648d3d0aba356c5468b99065a35ec36b8bdb0b3d022e23380350952128c09b808b023a11c4052408b806a128c2ae85590ab62e146a88d052546022c1928cc4811715742ac80351a0a01143da81e9070211c431695c91ab901160b38137006a1b142ac81e90f5a155c251804501164a8c09f81f108c25a7426784d10f8a08042898cc91af62e6404884eb1a7907c60b380350946011409b808b027e15742ab8d632546331c0328d2b1a0e15742ab8b87064a1ed40f481f110860ff451a413f8aba15640918461023a357468284731a522be409f857903f22e147838fb51abd04fe3da855d0ab207cc3fc8d5f0b4e2e1208ec5dd0f7a0472091c4cf14d21342045c08b014b01943da855d0ab207a40f881f30ab6119c2398d511aaa2bdc6938d0329aa338c05293b717ea2e0c1b793c107fa20aa052c55b0aba15646a894d519c61ed43dd87f50ff2364c6ac8d5717ea0dc44b8408b8ab2156c2ab8ccf083e35a2022c045024611c420f8cce808b11c400b80350946059c2ae85590aae11a46ad863d008a170428385e3092501162ab855d08d200d425181670ab2356ca6a84270c7a34ac15f8afb002e19e4218808b00ca043405285b51c2a22cc49292cd04c204fc5c3804500fe19946d542618aba155c9b78c86824715742ac855b0aae35a42368d50814b0434032803b1efe3b5c7c98fa702464e54103408b806a12a401a8eaf24b615742ac855b0aae128ca6a92a31ad2119c6a84065821a02940328035095612942168443093e0984177808a84c315642ab8f631c9a59947ac408b9cca3dac3bd8fa080cb0194799869b006a17042288e7b0c2200d439a825d1dc1019619580a5021a022c79c8f270806371479683f71e2a01942188f1b0ef65474722411d8f762d2a045c32b1e5a029408680350ab2156c2ab826111d2241414885251dfe06c40da8e4509460bdc7908f27090a100c08e808a84c30294086855d11a6106478d82611cf63c9c66c83f71e290cae19584471e710cae052810d085e3c6c177c55d08324a1c49188d7104a1ed40f481f30f5a16dc4a38ca925ad02962ae855b0aae029469a84671a4d03ce29981a3045a0762052c1b7014a391408680f306563cb40da82ee8657150407981b7014a391408680350ab2156c2ab8bed1a7a06cc77f848b1e4e3c84b3088e511e213bc276817f26e20bcc77040f38ab2155c07985450a7234f2079c1b70aba1564079822d03b2068c121c4671a5103ce0db8d390aba15640f987ad0aae34f469581a301e62dec578824719f502960db80350aba15642ad85570b9202941218519085a0f1c69e8d2b1a6a29b4b4981a30852)))) (q (q (ReplayFast.packedGroup 6 0x3d0a02ec20100b917ae3818814804b004c012438f8fda0e3a1a5c6df069507c602081f08bc308844a841578d1a177a013c68f02ad005601380148bbb0ef46c140018cfa00022e8c221143d172e113866c8b8f0c8474e42d785ae270a169c2d314290a6e3e58e91053516e644d84b7292e060422992e519b20aec4a281cf039916be1c48ada8b475924b264585871256222bdc6c50fbe15ea2bfc0df179d15ee2f9857b000115f60d082d112c901de03b80df299515ee37787388ad3198411085a1146a22a41fb89f28abb06d41fe429b853631ca2adc225043e2dba244ccd90db1105e32b8dee800b2f0c2b9871d121631bc63b8bbb11ea4a42001c555274239cc25593a10aaa1154739842d0066129c25080391f9a3f047e38fc30d46001400184f5091249ec20b45598d36361a2abc7f111260e4a07bc01701ee11e22aad3a124a512f6383837d05a212f4a8882bb102e4c922a9c95906423baa2a2d32f00e5149e080820d0175059629081648a4b307c9bd41db80fa02040ed442388f2108c23240f781ee0caa20ac7850829104e53b8267064229cc3e189dc87e30fc4209939529f907ae4d08b3482eb556452d8bde82cb07ac0ba855480a31b7c02840c18b6e08e2039c0732742407a05ec7f90aa501ce0b291cb00e6030403980bd1db505962f980730e85045e37887470d8e1f740328f4e818302f480f81170d36111421686110c1a428c2208443237e178401791c9239a18640b291cf2c2653443b996311a92568468040bd817a149429390a3203e10b48df809b005e12ac2528045239206d4060881b08864a1c8e6841b09ea151205ec525017a110c8e640bda39e149429390a3203e10b48df809b005e186422091c910e2249c41180810179059604d84ab008a06d4060881b250e05942a2c49f238d149680f91ad1dfa1492293d01f088a46b42008525239600d431c4525822e0fd420091b92c02472a291c4ab0089144e2c286ca8a0f298c3cd41cf97ee11e20e4c1c9039e084a27bc28b0c550476296811c89df4c442af40f9966a03e21a5c7f106951346a118b2d1f522e7a267cb9709b22e8a1c7c7e90fc6361218cc319071e3cba257c2bf0c7512666b1939b18910d5e1c983570ba1124e77b8fea890b3f3413590c8890700f477d446f85c225e2236c46f0e521cbc6564429873e1dd44f7416f89a6133c0b792d0883b0a0416043fd9bc24b32044c037036a02220a0c1412742409a0a0d1cf08824754022817d088a42ac0a0842d238901161fe80450d361072022d0e52742011220ec5c308a2433c12f93a11fa110563c6839287fb227487043f38dee03ca1ecc161043e01fc47643d7879a58aa1e3c4eb1b710f0e03e93bc83131fa4275818886ff0a2c763436f85ca220a1a6c4c100c90cb67ca8478865710b42324325989a3ea468f4311a66221da150c101041a02f2051c46b014509465ba8b7b16fa38145b240a3857e0aec73f406b895a15a40e6406784960a8201ac0d9088a00d43fb869b01461c1c39c806727420942033c0a30e0e0a5414686910d3603642388433088a01ac03340a3851a1a6c219844505321fdc05185cb1f21028e34d80d9088a00d4051808f04a31b7c38b86e50649028e34d84330fee0a644ae832a80d71fdc1c98299057e005c128823100d6162c2c885ca80d7005c1e184d700d5019e15f846905320af403380c901ae036423884490fee005c01580a3052a094c188830b0462082c2e38ce10dbe1e8a051c29908661fdc195406780ce028a195c32d057a0caa196c6e3048a0a34773432b8e76264417bc70714b903fe30d8f7c806b29c401a846901fd00d601a846905ee1b7c372964b01b20c9654e8295227d0bde39a8f691df900d6234803501ff1a6c513404385e2060201ac6e5057a11142348471057e010cb258efd0e6a1b7c348872d0fee03fc3d480d701b200d4118952106bd03fe15f804306723bf201ac043002e03fc21982952aa2112401a412f87fa100c4344035852a0a343728339025e12bc01a85a2825f179c25187c11bbe531ca07870a81ff005c1f283e101b203241188aa3005603fc09742ef85de0ffc1fe906e85df4884201904285af266c85d83f91f910a461bf9588851317ac1f28015005509ee172866284c33a5489842438d2a12ca103d56d0e4d07ce3b9877923cd07c601995b08113022440d834883d325b47548b030a3a2c1a0dbd03f07e241220bbd2ed112a51f43c04167844e1f9c03e84e9066a54b4a4c8f130f6e07bc0f58176827f008c16b8288825717042af860c81cf0a7c073827a800300044e0410d80024d62079c001251503360009442818f000440840a58002204a048c0010f71022e000891a80cb000442c40618f1e1e241c9405580c24d4a028c9910f3d01262348be6808b09ac7e8403f9cd21c8c54e4035818e0122004c5e3127a5a32000c0010012178c01a85c10c1a1a6c004c03f001209ac7c6403f8012376401f8001801200047a3403f94e20112004c03f00ca00d40048de50b8201446db869b08a209746d34051801200fc03280350d92379201fc05500a200fc49a820680cb0114538800100124e846e5400980aa01441ff817d00110146000804500a2111478a4051814a01140288a711b890146052803500ca3ccc028873504ce3b82028c0350d360142032c05502fa) (ReplayFast.packedGroup 6 0x52845b942e1a02e44b42958f0885730bac15542578d5e3b920e2c7f1038907c60f88238846f077c0a88a1c838f0fec5c040f584fe03d2030cbcb0d360182095c389053903163f183a9114e24cc7d4926f0cbe2ca2030c5c10c1a03e439587d900c21cc4095823705160a5c14a82c102320404062933f0d9211ac3728b35038e0e0c95782570aaa1a3c1da4257870203ac3eb41c78d92046401d86e50e6213bc1c881b11c6212acaea8bd7076a10fc89640f9846e0b04062872b0e621b242e0825708e61f64306812b00ae178c3a280f90c5a10543108437181a1b14372949b166a1c2c31a807281f3170411b80c50582095c30685e30e62046499f86c905720b8427784370dca127c0e380f885c31cac36494d2857308dc16085c104ae1834398812b01a20ae422987870a6a13ba15cc257046e0b040688e830539095e11b82c10232031439587310d9217043ec860d02564abc2f187450eaa1b9459a803b00e60404068825716820fe4255849f236e42848cd891f0089095e23980d100e60ae4b15969d040207e4251849b0baa2a7424f825685731b1426784c3044630143758a9d150d088e09b8f6c818b1b9406241638c9218dc5ea883504462f4a062c1630e561b242e08451063a05a40b681f910e64e84398812b0fb251b411b82c9038e0d5c954835d058203142e0860d02561d5436485e3053a111c239810304ae2a7449d8ed084af1a043758b8f2345058e39586c90b82114418e816902da21cc398812b0fb251b411b86e5038e0d5c1ae82c10886058a11bc72b0d92170411b82e108a221cc18e8209057209f412b42e181ce0adc4ea4293a0ca3ff47e242378b821f6422882bb046e25a41bf8292846f170415d84510fb208dc13e824105720a4e0fd898a846f1b242e08451046e095e37281c6846f1b249d085c105761cc4228872b046e534c36493a10076170430685e30576114427781cf1f360e349d542378b8218342f187310d922d3c2e382f90dc212ac27786810a0e3e6c0e7423380e6467c8c5919907e2466a0b1c0c50539043632f810c828b038c090c65f25d24f9a086c7e50d0d00ee01d8447204a058c1198fb9028a043201dc163202e08cc7dc803b204204848128431028a406c21d8297117240544128de68243058c1198fb90c5a04842294163888210b48108163203508ce80b844b089210cc8129021203616d414a828d202a3fcc2418779068e185c0228a472009058e2558445008a3ee4044849f203905161498b4082431704216842f02422d042f18efd0c19048634d812108624092090d0170a7e22bc45d85c108a23f8c31c87d91b0e18341f585e300e640640a285a917fa407425c84550946142c215802307a50436217901b0d3617042288fe3202e14fc45792870136106c20c86191166249445c8825117616d401d83ad1b6618e43ec860d07d617342f187450b0e40647168fa517723b0422c845700b616a40ca82190fbe1ff40b186f902190226090808880d708cc2f282370c1e114454494a70fe5006612b806b070a0e2c1a186070582028c12b838507160d0c03593ef087a060400e85c3267e0064603808680d70e141c582570b8616fc2c685e5087a0b8418982bd056e18443ca85b905c20e1412b82bd056e325c3a986110fe20c4c3ca838b0b12170c2338a2300d50b861c2838b0672095e34d86110fe216fc12b93130e79095e1c2838b0c220b843f8878b04ae0aec1f74257a4c2095c2b043ef87de0e141c58611065a0b821f7c6110b7e151c98994d0870b16fc38440198bca1d542df858b070a00644cb861085c316342f287f127de4cfc1f7801d05c21d541c284f08e6b02342a247238d5251aa0e2c9c70e7a584c2ab9312837f089c1c38d97136503c63a487e3044206541ba851f038a28ac27a80f1037d088e11184e72a591c863d387b10d0d1bc6179806107211b8e50782728c9b0b9c5e644f5838a4a4427a93e48c6b130c4ab84cf9252133c4b5880e87f72d9448e8b5e80a3493483683fb2469001e3f880512b6656d438180070e79014600b82970c6a01422a8c6570aa21b7c96d44298dbe1932120c27d1d8d07662ff8828834f3bdc9308b1b16b64a8a0a5c14b136e40420a5c3f50802465a09ac5c3026a052c30641358b86085c5e5860d0e5e29b46a28fd7085a17cc2f181a708f22bc407b87a500fa008c09a8c39046a3c6465e41a7864211ac67d8c751a55052e190847b042e052c5408521290a242c47a929119f2178c21685f3034e122c07b846b098633f467a952d2476115c915414b888611140a5836d08f6353436d8d4f08ea1d141208d43091624a4733414b893e128423d8da31fb205f403184291a92353436d89291a9e122c23a8d430e8a0902078c13b24a22c8a077c22b040603bc078814b03b10dde67f837517e1006e008801b04960dda36dcd490d823402369c89d207d1b2e2db95c08d8f2d8c16e46bd856e096a0d7c2bf13f5003e0d7800e8d5f09a41338fc88d471cfc23b469f866217f440583ab0f661c820e2ce53038a4f8a34ac7070dca0cdca6846939ee2353a347c29705160e44aea8bd7068a37b20f5c1eb011919b614583008ccb106c79492408cc7036c0f692790571193e114822715d1192e23084528ba30cbc2e8457d86fa15f231ec75d12ed059e2fe816687b313841ec46098fca)) (q (ReplayFast.packedGroup 6 0x11cc15f8d4508d634ac32f82211016351a00fc02900e611042228473018a05ac27484e7003e05e46a78a8103fa16144bd401f88e6110c222802900e603140b584e7001611042168119020237bc07c84cf028208ac2c2810326b6007c7a0835c82d7110c0b58def02f300a4039847304e225ea0b5c0c5005201cc235847302d603e40d7817916ea14c45bf417988e6110422284e517522a040fe858508ed05ae0148073018a08a42208445088611cc15f81410b0a0aec59d84d9165607645c940f9808a1114216846b057e0f2c1e480f90b3251ec7148e4a818b0114014807308821114216844308e6046415f8a19098603144ce83cb01f32c6464a8f07093e18ec39f40c58e0a01cc2738a3d079637bc58c8f072916128473a80c4808b00a4039844308e604f40228a1902d6139c6f78d01057e11cc0148073098628642208443023203e20b5c473005201cc2618a190882110c08c82bf1bde2dcc07cc2bb01f1011609e826f005208a43f78045057611ac1d588a1114e4bb4499817902d62c9a0bcc2bf02f22cbc2cd8b2882f30afca1e81d917110506039854503a237bc54084ce808b0aec0bc401f80e6128424f8141008a26ec0be801f204105e60148073027a137427384e90fde08a41378441088611ac15f83ab11522284453891325da24cc0b58c3b187a30d461986871bde1c142f98c3f264a53145a58c3682d711ac15f943d1a5a32ec619823d0551050e275816a827b04f415d80bb04de00a4039846b08e602142758143035e05ae6b285691895050e15f847308d600a403980bb057604f413780850286058e2708d53188a15a46b74143888637bc74a847308d600a413780850236088408c82bf05161c14220844504c2020c1da93ab0c76018481390210876094209ec2bb005201cc220844308e6046415f8a19098637bc68f80f985163a5489880f90c7d03165048044817709bc014807308d611cc5c38b7b057611cc15f8b9f16da2cb4a1e888125da237c49693f907ee1252042c2bf16f633ec61c8d451a56523c2d04029810a25642208b35112e2c5c15f847315320a945a782bb088a11ac1de85830be600a42c28c0d0176130c273893b018a1e6205dc575121e24444628933080a1034041813d058d02161e5842d088a021405d82bf1fae0464383946d08d63b2c2208061038a0aec2e1895b03f217cc23986530516083c11b816314ed04f615f92d9092a545459440bb8232021439f84ab0e0e11cc2358fe71f2e4c942208445085a110c087811b093e143c05d8d39027a016c75b413d823211043c840bb84ea1cfc0bc82130d6e23ac2c1846e810b0afc308847308d63b2caa6800b088211142168119057e04046ce8b47145e02342ff82d720c648b491e802f2c6e115c2c2883880b7074426783d50dd6148428f84e11ad100a615f89f50c2218ec222842d0796325415f86110dca27d42e18d87076611ac0b784a10cd9002e00583210886046415f80bb0016110c08c802904ce41ba014c2690017110c235847302320afc00587130c2200a41a0915f0616288456182bf00161c4c30884432491002e222842d08860464080805b001641bc7e590570136050a036c2f10781002e221842d00b609ac921800b249e11140368101128e208c431968080db09ac863405b888a110c08c82bf1fae016c7e5825f2125016e005802903ba0afc4fa863b1fae1d9c34c80a308821114216844308e6046408082a320ca41ac8399057209a3fbc98a85bb0762026c02d810f023601b420880851fba074409e894d1bf205ac81b811f06de404a208c04d09420f0482f82e70822404a036c443023211048359065088a11ccb15955d03a202140dc804d00da0bc481b42a3801600a40ee82bf1fae110422182a304be456a0eec5c3057e18344fa80570ece1cbc7eb86990882111421681dd087a261c401961709dd10f6115815301de369419c41dd8456080469c925903ba01341458f0d067110ee222816f2c56128410085d486f30afcaec8cfc8547110c00582bf1fae2eb40148473181a11142e182bf0c1a27d47eb86990146002c220842d088604641518339021e046c15d835f298e0de414583cb1e190de63d1825128b50a8e01487670882225c2398c0d0be600cc2e182bf0c1a27d46c3863b1fae1a64216844302320aec128945b05e20df414584ef054213cc40d8821250e241415181b521fa0de486e42a389e611cc606846b0a520a8c04189cb13720742151c2bf1626031458f425183721ddc5da8bf3182207645f240298886046415f802923ae02ee7eb95d480530464221826b2049002e22084450886046408084ab0052409485491d3008a06d403091d7001601ca014c4450886046415f82a30052431c1358fca80530afc151843b088a12ac08c925308e61104216844308d604048af964b087a0944837808520ae41342d8809b07ee174c09e80bb206e206c40e802905164a144008df92006180c26189532b521e0a128c46b088604648af964b08e60afc0be826b246e0fe4128443d9d02441a21dc4430232419413592488857197c3308c42882b197c3308c4087f70aec13043f18b7a0184ae143ef9c721c1c03094d0870b02a41a141bf80fe06fa1c0c2f1068501ae98996070b8601aa1aec4cf2846146c5bc84dd1cdd0d5e04c94611c110d1e3608b7c8627) (q (ReplayFast.packedGroup 6 0xaec3b7835d1cde34ac61c95a9074a2dec0b0956680db007c08c8441088a018c03686c919cd01b62208119088a07746734063808a00a41e5801f06421104222842d088611cc08c8063045603bc03680bb095612840a9833903ba4a8c30580930986294499c871d18c102ee0368063008a00a400f8321088211142398d391006077c4c3836d01761b1436487330dbe295c26184cf0e3a1b5205dc44500c611040ef89df033e063c00f811924a6261c4018d3900da03bc11581b1008a00a41e483cb085a110c235806b048607743058d710176030e0cd870509aa0a2427b8108817711ec1b6832100161104216846b08e6046415f84c30186133c38e8feb0fb61b5411d828b074a1d9410685271152228440d882111924bb415d9287120a140424c8d3d0bfe1992036c44500c6110403681df0362002c2168101051608342db8e4280db01b400f811900c6111422080ef008a00a41e5800b085a110c2398101095612840a9833903ba182c26787790ee6024c7df91f7207200bc07c409383920a2c786406d80c6007c03684a102a650aa036c0290e0a11ac0cd806307920f2c2208445085a110c69c80cf03be3c1c26a83e5093e12bc084806b1ae213da031c0450052007c220842d08e6018c255849f0dca1b7c036942b03a2016c0dc81b50d123002036c02900c61b5c372849f003e011436283c906421104216846b08e60afc036942b098607441ca87e306ea23dc54088a1114624fc49b877f0f5e1d143d889a90a1e040c0738d5b173235e42b48c4680db018c00f86c90285018e02280290796007c221847300d6018c05d8737018a024c267834b1cc6043c08d80c300d9024e00f82bf095e0f241e5800b0202024c23640c5803e0afc6c3805700521cdc257872f00d611d402283c907961114216846b0ec603140b789b9192a37e42508113067103163b1801f02320afc7eb8473181a0f2c1908441098607441ba8a8128be043c08d80c500db01b412140c588e6130c2f983cb064211042358119057e0aec2688163026902ee014806b00c6007c08c80450642002c2208445085a11cc0a0847b0942494c0a180c50986074405d884705160834150881b250e106c829826b2481050e01484430c16011423984cf018b007c01483cb08821114216846b02323fac08d964b0189050601484430c16046402283cb088211cc12181411b8e133a0a0c01f088211cc08c810f02360f041788dc70177130c0e8837514a101ae05193fc80c7007c08c804500520f241e5800b08821114216844308d611cc087811b00d602ec23a8737028207440dc81b500c6090c1e082f11cc6050c82340638942030c031875302871dcc26741418792007c15f80bb1b0e015c0148737095e1cbc23a846b085a111422083cb02de26e464a8df9094204f619c889702271d846cc835905fd02ee2398443085a11040058029008a046415f81010c1635c405d870516961bac1ea8a0b0bfe020c3e490548127024c089406b857e592c228806b1ae202ec062d62b192a0abc02e40bb83a2016c26781b50a1e1dcc2508062808b110408c82bf018a3f5c022906104be454a022c119085a1114005801f0052031436482bf1fae3cec38981010176011207cc6190ade3e92062c445085a110c08c81010f2e03142218445085a04043cb800b085a046408087c904d64142062c26b1f8902ee3b986cd1b5a250a022d23f0f92430a014c01f06421114216844308e60afc08080290c223de2014c01f005211cca12932e8053110c250849f0709007e0148073085a110c2358473057e007c7658fe72a9a130c6f784cf008a02ec54084e709ba07446938d370e3a381473785f3264a505205dc473005201cc235801f1fce130c022822108860f241e582cb088a10b415f80bb1a8a34ac09e94bb059a0aec450823b14f630e205dc045005201cc235801f1fce11cc26182bf09c2354c6b7856905763112022c473005201cc235801f1fce130c2218ecb2a9a37bc26787e307920f2c165800b088211142168119057e04040228b87173e2dec5c8862f079e02ec85091bb22d6406418d82cd057600bc4c487790ed20b0c11d8b2d074a05dc450404588e600a4039846b003e3f9c26184431d9655346f784cf0fc60e5400582bf05761c7495e87691152228445388df126601145be8b7516ee2c9c619834d27f1011615f84d91706166c5c9401f803e00a40398473143203e4261401f803e11ac2398045170e2dec0628ba102820aec596414188e60afc5cf829f01da291443d40c588e6007c15f8b9f0fda11ac5c3865f16f62d541ca80290016110c6f780f917462e441e786ff05762cb49fc88e111ba22ac048876b2a51011600f802900e611cc15f80c509c201140d780f91add01160148073018a13ac270816b0442007c022800b08821114216844308e60464a5d88a91142237c2b481790286197c0a08def01f2133a0a1c02900e611ac23982bb028505e623982bb184505ae00f846b08e6359407c8d52828318c43f6839500e615a40a080650df61bf40b5877302f2305480d83f908b505e68ba84ab264d05ae85291c122e20ec49a441418ed21d248e08c8f22e103161108395003e00a4220842d088611ac23982bf1a8a34ac65e87ed0cbe03146f780f91a9234d437f8a05020703340328cdd0e921a2469e40c5803e) (ReplayFast.packedGroup 6 0xa2050c9a7003e011402d806d08e630343f5800b023215cc4888933017628c419a8ab91a4a02845ae837d018502ee592860916e101b6198832f1cfa3e24a11405b803e269c02d80bb065e01b45999439161501b602d80bb008a198419789a708e6303400f846b00da54eca1185ff1eae212a036c32f06460c8428c83d500da2a5c3448809081e2c3c58b86cf16a101b60368f9c8177016c4d38473181a011400f80bb018a11ac03585210cc21fac2b9953b1216098c2ff92ed273633d2062cb73069e212a061c661068a1fac2b9953b1216098c2ff92ed11ea1e049cd82a903da09bc4b0944d27b633e205dc05b0642269c2398c0d008a007c0058119175e30c459283291842028425e8c2481435214486893f109214841b98487043a1d2c44c8021264618c40598031262d016e4d3801f008a1b9402d80a10fd611cc6068573122224cc48592ed121e210438e80bb195e309c521846b19e902ee6148b251b223082050c473181a002c05085210a3601acad0846b03a239647d78a350bfe2faa050c473181a02840548cc31a0230fc23582ce81432dcc0618b8080b7269c2398c0d008a007c19b805b014202ec0548b730187076459940bb9a021bacad09469099d02a61a784e72c8230c2050c9a708e63034290846b1cb201ac0368a3480d72c4c5d7834f17b1016e00f80450fd6269c2398c0d0ae6245c4558911126652ec0358b251852016a035c01f008a1fac4d38473181a15cc48b88ab29762444499833700d6309c03692de80d7139c0394045803e269c23982bf00d6303415280a1017615cc48788410152011438e8fb71b2234448058cb48153007c15f806b054a269c2398c0d014202ec2b9890d10920c843cc80c31a462dbc5f0837909ce03140b289b3026e1b9417e82c305a202a2062c707057e0db45ea951105a21eec51440c3857e508c1978a4e81770afc7f480bb065e32dc58f40bb8d860112054cbd5054a15d4acb890b1a462f8466a889506a1028615f80939a9a2fbc5be8cfd065e2a02035c46b003e0afc4d38d9d008a01ac0498d2109d201cc4d3801f057e367402280931a423eac48592ed1a1203ec2398c0d185a199c5f0852101da36a41cd84e9022e1b3c005853b185a03b43338be1287a0ab4137861d014211341b6837d05e64bfc0f39543007a04e4516409395021b04607406b9a461b046c24045857e2c7c5d38a8116dd007e235806b08e6007c68f87df16da269c5ef80451a0e197c049862d0a7633ec2ff80830cfe24c449688c525da22543df8d0f01520aec41e40a9a71e4afc54a8cd2812711cc00f8d0700d6347c3ef8b6d008a0aec615809306422a6467d85ff01064b7c498892d118a4bb43df939b13a6343a049c4731a0e30ac08a8b6d0232024c0549025010633ea054c0ed0fbe11cc5b68119020233ec2ff808302421f247dc409388e6341c61580ed0cbe1f7c5298b6d134e2f7c606800b066e0fc4659883d03a6057c9e7823d10fa220497686191bf6223446f892d0322065418383090e461a1a00fc2bb08e6007c0358ba3134e30341978c4d03b23522036c5f30b05007e235806b134e01b403581e3114e24cc45092ed065e11cc049801f1a55024e0358045134e11cc60681190cbe166c51a85f3057630e4521939b197a08ec19b913080db11cc58e8e5308d6229c5bd847f170d011603589a708e630340228b6d1742202c32f846b170d0116035804508e634742fe800b02320afc3088cfb010622748204045934e01ac2398b47181a0afc0228a350bfe3842022c473181a2d1ca5d865f0cc2011415d8c4a808b11cc5a38473103213ac022406b88e60afc68d89a7181a0afc4d38473181236045cf832f11ee228c49f88a1112a22a4464884d114a2104005810101e235e46a2806b01063edc6b7806d1996202419b92bf152a33a2036c21702be060c09b86e5096611ec24592911af101ae23982bf173e3514041832f134e302410b81191afe06bc3088d8b0e4a062481186c5026e14ec05440638d7e02c2022c46b1a5500a62ff842b2a5a0c9200fc4151325002e00b8441088a046415f806300163f1c00f8fd704be423a00fc06308820464222800b1f8e01b40228029003e0c8422184730c164314201805b02fa41f425584a10281016e5c08b1516ca2a045bd400b80da018c022802907920f2c00f8441088a10b4239811900161b2424f86e50dbe0ce41dc92a30356016a005c09300da018c022802900161114221846b08e60464121806b0c1602ec24586eb0772592c16b406b888a024c00f8243005201ac03180450796110421682bf08ea1cbc257873700ae361c0618df9091604f464a40c38792046415f860d1fae002c2208445088611cc4d58773099e0d2c2f388970671024e0368063008a00a41e5801f00161114221846b08e6046415f84ab0942024c7eb872f02de26ac3b984cf1cc60ae417880eb046a0ce2049c60b017617b41dc406d80c60114014801f001611142218473023201b404984ab0942054c19c81dd2546182c05d409380da007c08c8063008a00a41e483cb00161104222842d088611ac23989df1a72077c0cf809300d607743058d71018602ee26787730909024e222844103be0db44ef818f100634e403681190456018c0228029003e0c84005846b08e61b2439986df14ae0fa426184cf05ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1608d810f022a007c00880450346084c002833902da10dc1458025002e0672002c045002206c40028061022a00a40058119020214f422983f1005a1d0c898848912cd011602c82bb008a0014030811904c1011602c800500c2002c08c80450e2e5a14898404580b200440d8800500c20aec08a8045003e002c2398119057e04045c780730986133cad487e30756229c499806b1cd20d746a2806d0bee259a035cc050706068426340598232002c00280610236007c1a18733008a00442358029022a043c15d833900b202841f4871708e60c841114059803e0ce400882bb0236043c0058c05180e153c4f44011800a018415d811b021e011400f847302320044035808507220a2c02c875f1bbe1a2c1b59561061a44c2042c045003e00441c88345023204540058e7305160014030802902021c5c4d196850e9a37b48af406b80520044022801f07220014030811b021e045408c821311d601ac022801f00220e4408d810f042606b4239800500c2002c08c96850e2e01663758b8f152500460028061022a0114014801f00160464008820100b21c2c475806b2d0a1c5c54e406ba2620d0c19c872d063d016602c800500c2141202cc00500c2046400882bb0052007c15f887514e60d0c19c8a9f0e6602ac2f4846b0ced004600280610576046c0878045003e002c08c821300225a1402e8717153a29ca008c11b021e084c00280610576007c08c801102e20ce41304011800a018415d8045003e11cc08c82bf227e12fc49d8a9c800b00a408c800500b200448af4005803e025419c8011023201ac00281370576046c0878045001611ccb428f3d00ba1c5c6fc808503920e446ef8f6c810b046c08782bb012a0174109801f06725a146fc81190016004438b80051e7a00a40358115008a11cc43a826f012e060454e92e50b262a14550846b0986377c1ae8084812f132c0e58e8308a5016602c801118a901660148119003e02541a183390e0e00446b8806b000a0aec08d810f022a01140058473020239cc1dc80a1099e025c89f828b0e9a02640518201061a01640d881d501723fac412877311721f34262853e8147084c0e48355063d02864478171180e23ac1094097899e1de43ba84c51525025600f801100d60aec2398119018501ae190873f0119004615d801f057e1844035801106422cd42e38707102d004603582bf0c22007c00282bb0236002c08c8095111e0d6c19c8073012e3c5c08c8029002202843ba95d481430aec022801f08e60afc5a48ca30152329a008c01f001604645a085e30e3611ac10892d10022049a04bc01f057601ac04a888f057e17cc0228473128232045498c7f18d2321460c87791f39025603582bf0c221c4c08c81150016007c73982bb08e6025403983390e5e0fb470e89bf29e255ca04ac01f057611cc15f84c3012a025c23581631685025e00f80a6812b11cc2618045099e1f8c03580a3057e015c30880050be60aec08d810f022a00a400581192b520eac453893300da1c74540851903a212b422981cd08d6142c0a880ad18ce109c23a899517ae2994aea843f076901b66a28495187101ae15f80570c22007c00282bb0236043c08a8029001611cc08c81011ef6286c38388eb0426207c0ac8171061a279439e87db00d601cc5a084c3072a56a41d58a652baa0ed44508f85012e0254063406b8236007c002811500520afc02b810f143623ac7bd821302e20aec40f8473023229845c780a71765001600f80bb0686001439b83390576046c08780a301420d7c4474005803e02ec19c83430642002c25b851900da11ec02284731c6a1f6c0359263180a14d4002406b803e02ec19c8119001612dc28c82bb008a11cc235854f0f521c5c03540bb8576007c239811901761cfc04680c38e7e09842a240bb801612dc28c806d08f6011400f8473057e02ec59a80a10916184443f87db0a9e0016606800481770aec16480a18016043c08d82bf00ae0492036c00b096501ae54e8c7f18d22e3c9c14045803e01140358342808b0aec0358045003e023408c806104c211cc2a2406b8dbe011202dc54516361c5c53f4045803e016c022808c80b7007c2398119057e585c02d83430a8a18441fd4045808a016e01487f1003e002c23580d10a9a26f407584b6808b3f94014c0290b7e0a3c29d801f02320afc31c805708a201140f585c7040207e41048a1b00c20a5cb098368808b0afc01486b1008a0464005853b1681011601482bf0b7e1144147801f001604640808115052e14ec9d58bd7076a0b8404c86571536292a014c2bb052e00a400f853b0c5a002c2398119057e44c45399685008a02345c7802d17661c1c36c8c0d1f2e0a6a022c01f0a7604648989685052e29cc15d811b021e0a3c00589d10cae00fc54e8e6905b2132a014c01f0236043c147853b0016046459a8297057629cc89886572d0a09544e885950f3a00fa00fc2710576007c4d38473057e01143f5805b0052303403589812b421c74453893300da1b0434f8f450c121dcc599406d88e63e2427381fd1502353a035c7eb08e630340358573121e24444a48933017611cc0368c2f185233fa036c4e90bfa081c3d9871e80d711cc60682bf08d628640358d7d0a4210aca96402980b6011400f89a708e630344ac806d0142280c2358809143201ac5178be30a42) (ReplayFast.packedGroup 6 0x4460028aaa821f001457f4103800a2b9a080c00515a503ee0028ab681f3001455740f5800a2aca078c005161103be0028aba81db001455240e5800a2aa2061c00515c103060028ae481430014574409b800a2baa04cc005159d02260028ae280cb0224000404f8796013a00cc45100c20062008d13100c244d4008902680831b7c0e24001800200145e5869b113a40a42e184450886110421684131f7640dc819902d0c1a405430c809b053a1b2439b94e504fa40e43d184ef10e213cc5d5400194e644fc29d90370002019414f82af1fea186c9828fbb088a363c020902880cb14ec81b802f0b623bdc0328fbb2576217c49292d7205a10b44c68a7880cb3bdc032844514f101965379030800329cc29d9037005e16c489f8269000a19e42fa85fd012a3fd404c80a1053e0adc061847701da00040728c15018240b41d6842d2051000629d90370cfa19ec2d88dbb00ca1d144d4903913321a840008a13018103b600288271142041ca948ac881cb1aa435390070c8240ba061ca73005e09a489f85b10cf217fc29d90370cf619f42fa85fd01420a7c002809501323eec7fa80c3066e498481583af01ca030630d858710ae216c43c92830181039607680e5200d03b67fa82e705d20e7c81c9417172a40a421c902c81cb1a94372903881870a7c002853b206e19e404a80991f763fd46dd83410616401c06180e50d5a1aa403240e5982a10cc81640c3800a209c45081072a522ba2050c0050a76025422640999fea0b0414f9304812b0abc16040858fee091499282bd05ed00c634b86790b561c3c04289af135a273c018855c809311c404c804916ca0124050800515ba031467d807d018633fc2148d010fc2543467b8095021620b4488857328d239d204ac005012a2b72061cfff1f550286002804902ea2b745b2807d01424b042348cf4814301245b28bd919f620b448894851f56340467f869b136a31a2024c0050092028419080c3043611c45788b7b00fa03b441688a707563f7c19b8c7e818701249fa800515e22dec03e80a10642030c1a184291a9203944e240c380924fd40028af116f601f40508321066e351c0728ecc8143012405087e901864fd40028af116f6091c072c0e101c903b696084691a55030e0508713145e0124002821b013a22a4417847115e22dec03e890901c9028602480a108e2351a050c0a10fee5a6a050c707145e1c44238854480930124050869b0381028604c95a10e3a146402485670d2e4cbc23480ee81330c84517869b1d2d012600287ef01a2159c0248a2f0e3a568428d932f08d251a46948aef03b62782024c7f70e0e01241908b8f0d363a6a024c0050fde034438e851b00922de4577807d08d227846944049800a005cad0870701e20cdc3f780d10e3a146c28c80350fee01242b386970cf211a404c8e5d0142038c076824709220cec39c80c30b222c9c335824d0ce64abc6c68434809300143f780d128722af46b38b15065e278402440f18fee1d0465586070c0a1a3426b83ea81a3034457a40ef8e2228846fc8fe725e60d0c519960c81db040400b89e10e3a2a040ed80971acd039615e8c3881a311a45c0824701c634c2067cd4f0db62e02062c21f16c9030e95e95a11152028446f9449081e4fac2298f41093e35c204cc093057e005c04c809715dd024e06880c5012602cc06c8f4a8127030c6a280d11a7e03146a6851b19fa024ca11836d28e63202049c0c301263512062c2711901030e06780c31a9633f45be8221145e0274454882f018a4b042338d2c818b01f45be40c38a82533c0688d3f16fa33f40728d4d018a030c69640e5802e1b7c23381f5038a4f8444d853b1de228dc3a782f11506288c19c40d181a203b46a640d181de034432b80e481df034408e8d370a5a005c1b680ed1a9a1d4c0fa80ef146e1b7c29d89c70aad03be5be816119fa352c517954109c61bd42f082050d8a229409b94450b1d03b60678cfd0fc603442338d2d01c6091c5be40d199fa033c6a287ef01a203b46a6892f06e214e466f8c811ba61d7c1489493187602cc65f811081db03441b68d450a6e1d4c48a83471a9503466a295972846146406880ed1a9a107c93a848b1a6e13745be40ed81a2033c6a282270fde0ea44548913290a184c5f740d19c76033e0028af2818b2fbc10b851f032a1f8c1ba8e53000a22a4579882f01c61dc496081731349030e11087e30ec624bc1d488a917de244ca4284671a8902ee34b8467139902e629d91308157071c58a408984d600be05c80c3016602ec8d2853b24024e8481a802f088247fc05581df109e022490187a30b661dcc4f8917917e647ec5379687227d0226061844123fe10b48f780ab073e022424f91f481574e8405540c3a15e227422291e281774e8453a40b9913a478a056c2fb0e321a8a055ca730a76480489f84ab0942129c8fd920323ea17b452887a30ee62c6c53791eb097634ea054c08d166a4c942b040a3844e3294960408b99fe022c6a340a194ce2dd469584e91116025c697409995da2aaa04bc1a3106e49c40fc8e98812b038415e8c2681170ddc28b8bf0810b165ca958401240d01b656b8ad10a362b3a035c5df27f901662dd86ca8027008c00980f4808b14d4258402d97b22af45ac8bee805304140f684fe803f1bdc045401184ba3fc2005c39128a1)) (q (ReplayFast.packedGroup 6 0x59c23b402982a631dc2908c732696243442487e1016a01f401440b582a631dc2908c732696242c46c8c0d017a31bc05a8f00817b054c29a93d30d12501c63540b598e631dc0a985212696242c47a81390276303463793e302a64d2c488882d00fa324c960857e807f30346388b3902a627fc63b813b0272029462e852126962434424805513b600fc60b8c6f04fa3a942c040a58a424d2c486893f1092242c44a89170fc20e5ca01835103260e843a58c13016a1dfc352815b014a0554063403f82a636fc4ed8c16803304a401f853b0aa21b7c1a5854d0c1602f40a28615067200641e583c91fae18ec0d68df90bce0a8425880eb0419006629d86df0a9a185430580070fe233c43a780f3003233b20aac0df06ad00fe01f8dee828b001c1c5869b0dbe1fc438a873e826305c421687a482530e2c003ce630a761a5c00341238ac20e4c0d28285031d043634b826481e71b8c32640d58d2e3b9a062c225018900ee364803a80bb07e402e40bd840a23fa05dd3a120e502e61998188815f15ac6da40ad852a082a04ac697015d016e3ba87cc80871afc118401f88ce010c3fc801f16e1010e9598b1300862dcc3ef821701ca2d9c30f8b64808706c42a1896303f207d400f8b710e0a58ac36f80172c0e12dc29d92d10086398a00fcb67003e2d942fd8b6701ca0f3435588d9125a043200fcdf9169a0e642a08b65024611ec32f80e501c604745b5805b042e2c4c0ca801f0af207e4b1584d516e21bbc2fd87e5012a16940798145125a1d2427c845f16e60fe41fa81f5242d007e08e8b6b0fb61fd43fc8b7316e21d2400f929080b737e45a6839916ca197c08e8b6b0a96533c9598b7316e21f6c3a485fb07e5007e32f80e511f6232446e86ab079a37e45a68399003d015601f80ad051e0a64323865527420754027805b033a1234a51805528b1016e9d08299007e016c05c804f015a0a3c34b85ef2c8e01540b840ad8d2e02b40ba404f82aa013a056c697086205c4147848e80e70a5c17d803e80ab08049ea8176807f015401f805b8d2e1ac405d817480ab00fc02a86970a76016ca6887032b65016e06a803f80b64e8402a84431eea14ec39f80bd0d2e0a3c14c82971ce602b46fa823910c622dc0398657007d01ce39f84c50e2e01a495f8c5900e646c46ff902280ab195c2e2869700aa04a43768b3f0d6a307c221818108ce0b141f3853b026231646e141818d2e04a422185c50dda307c35a80550ff64e840b889b108c61c5c098ccc1030104a6030869702ea04a434b828f00aa0982094c53b0dba4c943fc85eb0aca067202dc69702e9015605e853b257e171434b864703b60c5c58d820103f208240b481290b2a1ad4098852500b61504122844307a6015438b8a7f030302f429d828f052e00fc119405b8d2e149429d93a100b504c634b853b0262018436e821c82631fe414441298b8a02f429d86470546076a05ec1a703c202f416f82db2ac2165409881290a9209640c08f8e8253069c05e95610a760b7c2c686970262114439f81290262069c05e82df0d7616342ca82db03c21a5c33484d304b61af410089f7055e27243c987fa825331642a240bd826200740d382590b26569412981e104a204a434b827d04c214ec7c780bd0fa904c6147853b274244c40d386970a76184402b829700c2584c09841a7834e14ec1488e39054e258c32181c1053607e43ea831c854f069c29d82911c72553c14d42a38d2e09340ce42a1895a0aac258429b8a76110c218844708ce3f9c62842918a760fbc06a4289888e15e20d3c2890d2e14ec32a81a708a2256c98c820103f208244f280d5138e08720d3c2890a761cfc0d3829080b7110c02d41a78caa191c9d0853b034e55343a142918a764e8489842898d2e14ec2e280610d6e195c14784fb264a1b742b0819d049a4c64631806902e90936126817484c305c41308ec684c70eeca614261886212d205dc1710cea03f405d425d8d661d74084425185b60b7400e90e2814b0e6c07080a4848f2e0403e8114812b197cad54041856e05d200bc01700810016002809481a3001406840bb800a02ea036c00500d900b6002802c812f005c04b4245802e391a11fc0050b4508f6002864e846f005c7614235800a262a07bc00501ed08c600284228457005c1824229800a1072111c0050659073e00281ce83d300140f440d3802e034a10ec0051399086e00289e280ab001402a4217800a086a0a4c0170291084e00b8a16842300146b3420f800a0ad2106c0170469081e00b8f66840b005c44941eb800a2a420f3c0051ac1079600282a683bb00141c641db802e3b120ecc01714a9075600b87d083a700147a641d1802e18ca0a6c017029907360028f10839700143e941c9800a388a0e3c0171545071600b8f0c8383005c32841b9802e14520d7c017140d06b600b823e8357001452d419f800a29020cec0170b3d066e00b85908323005c22e418f802e0eca0bec0052aed05e600b872882ef005c0f24175800a0b020b8c00508f105be002823082d700145584165800a260a0b1c005158d05660028ad682a700145644151800a2b2a0a1c005159905060028ad0827b0014553402b802e00aa09ac00515b1042600b8108824f00145624125800a2ab2090c00515bd046e0028ab4823300145824117800a2b7208ac00515e9) (q (ReplayFast.packedGroup 6 0x513c2ce854b0fea001c0fa8343011a4e848988a730f8e0cf2005d3a100163bf2014c19d22bd002e005834100a2002c23880350d2e11a434e869100620db414e802914424cbc138830f28d23662014c47100920c84005803106da4e8403f869b08d212fc079830b005101fe041808101ea03e4a1b80e480631a6c9d0806500921a6c234805127420c840058471006a0bcc17282f11442031c145964b012a01fc018842d01e501fe220807e818f01449d0800b08d211c41728a210d3612fa028c051057a031c00584711d2a1cd2063c05127423be2042c34326321cd2028c00b068500a601a8697057a35b414e400b818e00d434b829d27421a6c04280c7001600d406880d50d360abc02884692c964e8434b8029135d01463fb869112e60e4c063800b0d3600d422081df095635c2014c0c700164e8434d806508d20354b25803500521dd43bc87170882077c25580508053002c06a82af0aa211c40868339061600a444784ce80530c841b0802881ab031c00593a10aa206c434d86910fee11c489880d5020a043406f83390f8a04fc67684cf097d0436063800b006a51ca082c69722be00d41dc8679295a10bc22095c31ce612fc26d8181025e415206ac69b00164e8406380352262034602494730671031e005838900164e840d8869b006a1a5c14580c70772457c3a68679007216dc1fe40c78fee1a4434d828b018e069c06f874506720c841b6800b274215440d8846908e200d434b86792c9603442168d7105ae37e401c86c501aa16dc1fe84db23063d4c7fd40d583d618d476440d1806a1a5c33c95c31ce626bc4e783fd1359031e34d804927420ce404240958102020c0b388fd01f101761c88de280171a6c01a86970cf2031c00593a12b8639cc02e8feb097e0ee48af842f012a04bc0c08188812b1a6c9d0805d012a1b7c068876d227d034604a93a11dfa0bcc091405d8d22025434d80c727423bf44d4874506421b7c362800b08d211c411d964b0e2e012406882bd04aa0174b2380d5150e1c74afa40d5830e33ea04ac69b0fee1ce406393a108d2289c38b873f064235c4005869108e21a5c11b860b02ee10bc29a862b0c7a09bc588400ba7421a5c34d8519034a031c34884690016289c77e89a901aa00d434b84530c4a0af404a84270ebe514204ac0350d2e025414e40d58d2226a43a2872d06421b1423487f708e20db41798391255e0af4082400b8d36031c38b8049006a1a5c28c845308e21bac15e8e55084a03543728fcf1bbe002a06ac69b018e1fdc34b8236818f1a6c3fb842d021a031c06a417782ee3faa063c10d06da4e840d383210d361a44220847108d210b436286df13520bcc1c88745057a1a2408284930246031caa2412380920ce2082cc0d19ae07a408283a3115220bc09189092582310a091c7e3150e27144f088530a4203845d8410da742069c34d844108e210b401a8697000e0194086872d0956048c5e88a9d0e16073424f829d050602041e58fd9038e03cc26c8bc082471b94086c0072742069c34d844108e210b43fb86971ae21ce4b3e87010e06048c1e4810d035a12fca5684ce835b0abc63641238fee1a6c6b893a100ca001c348870b0792048a0d3c69b27420216042913081ab1ce414580d4834b1b7c2e740d58792035209fcd990c4e4aa415e813e833b1dd40c9c6850d710626820926520a906061ff840301022c8c9094177857a25ca0b9c08120c503ce01a86970cf241947e290510c325462063c0f3018e48ca0b3c08301c9056e2f88e1e82ab457c0a9d3050e99037e6e48342811f037c0854035811e1a6c01a40f58106020407a40d19a0235243f780d0806b00d42228efd089211a41a0834300921c5c3ab814594462892082c6eb010207a2079c40307ee4122063d06907f2491205ec175055e0364095403ba74200de44e9017006e110c8124037913a405c0638523018e227480b80f3006e0a2c000889d202e120c216901a806f3fcc063803b2046227480b80bd1f723654431885f1046249401b80f3894a4082063d027017a3ee401c862d113a405c220842d1d1a2edc80d40bd913a111480b40378c36227480b8871006e148c8134037836a00dca8440b584d6451a03fcbcb0e2d005e00b802918e6197c0a980e300fe31dc59c8c690032169c23b407f802e00a4639815300fe2eec10c87df0c3e31a203fc0b5299e005c22a802902e1005e63580b518d200a463985ff02a631a459c807f005231cc00c8c770fbe02f4463893325be305c2338c7109ce06fc78282630d06103400b80dd0c6206c402940bd82a631a40148c73003231dc3ef89112532119c63840b5811a11dc0148c7302a631a459c803f8bf61f94275803f1272253cb2195aa807f20c44228a6b03de521a014c46918d631a42388c711672054c273807f18e200a4403815280531f9c3f08477003231da00bc2bd17762ce46398029002e159c02a87eb1f565214767847718ee0d2c6374029805231cc3f585671672085c05e8c5d018e0e1c634402998e61fac0a985671672085c63b85212882041406381b30052317200bc15303de24444168c730fd62ce400b941d18d1005e63981530ace2ce408381b3002e02d41c8803e802f0c842a680170119031e488882d12160e5c0c981531672031c0b9810a817b1d54638815318e62ce402a854d146e) (ReplayFast.packedGroup 6 0x8c0518dc1026e1fe46578b65169e057c01b81830a760ce441f904305ea15ec8224105a60a45fa063c105021a024c081846702ee034408e83d9018d041608180930102008c02f93a10446034408294cf029e147c0ca811109c2031c2a084672c4205dc0fc80e3258258ac7838827079a11ec22f41118a824182082c0d102064e840498081027e2f2c0f489fc82033a1c01a829505160a7c14940fb811234145b5807d1e6d03e61ee803481ef1d4c06793e881db233475c40e98c9605c2072c2ef13ad029617d801681333b1c0b8409785f2005a047c2fd002d023602a845307920f2c07b810907c22c6a042c301002d01b6036811b04e2005a036c16b00da03e423381250cbe0124076811101ca0dd4adb406d809203b4a1c80e4809316bc00bc01700da08940248085065e051c3f68467028e01b459d861f167902160368085011a025c0498081011d025e03687ed0bfe31e411f89e0811b119c02440858092119c042806d0092082c04093a1011e533c046408f80da0124011810519360602046c06d010208940248023064e1fb41d38833146a306c3e794cb191a2efc32c823b01b60dd44b48000810b0d0c042406d802e04f4036832f010b08fc01d406d864201240368017027a0884011815902a2533c07d88f7114a22a442088c906723edc0a180490046056408e92a30bb60262036c17d027a005c23b81010b420f1c0a84049811a0124042806d01f5021600b8049010a023c02480852872056402a800706960db44f58098811f11dc360813c80db00d40248551002e04f4036808f02c501b602480851ba601b4197871c811f0cbc0248085002e15440ac837111fa4e0c0e4809700d9012601a8049002e023c28c8085044e1fac04680a5036250e428e8019193a018c0da861f191a4f4c2978391014f4e8400040a5811a0064052808f002e021405394dd0d86555a053c32f2635029600b80a5010a2c3419786c3177902966e98017011a025c05280a7065e2cda053c017011a025c05280852b2e029c5c740a5810a5684053823f167603a463d408d810a005c23b808d26e25682047c049010a4d2c48b88ab002e0e9c04680850092005c745934b122e22ac04783a70642029409d93b303c60d8a09dd32500c2584a052c0170092078c59b408f810a01249a589171156005c74583a706da001c0464021a69624344248227014a04ec010407580ea023a024c017028e021402481db14f901260a08477010a0154024834b28d204140e38a81012e0672024c141009211da0a0c6c101090126024808502820674a1c851d020a07841908416828301240428551020a146c19781e0810b2ecc042412f9e464f8a042d3a118fe04bc2ff814104a2093400b80350fda08944f094cb146a1f3c64380db0cb208ec4b482410002318400c8085067d094662f8140849b2d0c00b8141173a01f401d4247891620dc1008510848b153c9234219a4b64ff413941f5843218aa011c0230dbe1ba41a1802300c239c432b81f50dbe1ba42a58763048a0d4c53f93a1006e570c5398295051639cc12383c51e11091e4598925048e389c13591d6848f09ac8b94245a742008c030846703ea1b7c37487171d96316474f423797e22fa437a8b1481d7257c25840238fea07d423380eb0046195c80682951dd103ae0fa93e1201a119c0fa87f50a96195c1c5949701d63ba211ac271002d08ce0d18533045a0e249ff4115822a3822118c7790eee02ea114c0a30c0208a20dac08102b1045614f803481472e044258115012634041d388a9105e087c12392c1014634c20cdc6370001028e03184671a91018e4258d011702028c9d0824700c600da0c8c453019f107c0b840a38ace033a031c23118ca024c3f58567022a087c29d83210e3a4af45ac94cb0146146445280b303de03846988841187e060c09b81b517e634e4b15870d29460f8c03184b708a610840cd406387920f2c08481910056108414380628463024c3f583211a76091ca8640bd92d200d2005c00b017901060058040845f002c1264131801604c2002c00b0009024e0058092805b002c01640638016018a035c00b00d508a600586928447002c2ad421d801608d207bc00b01ed010e00580428437002c1c74219801608a2107c00b0445073e00581ce8417002c10d4205801633ca0f4c00b1af907860058dd683a7002c0e941df801639da02bc00b00ad076e0058c9083ab002c6ce41c78016315a0e0c00b1c1906fe00582a4835b002c5ea41a78016557a0d2c00b24d905c6005817082d7002c0b5419d80162f120c4c00b19dd061e0058c2c8303002c6444177801634220bac00b1749040e00581028203002c080414f80162f820a3c00b168904fe0058d20825f002c64f412d8016346a091c00b19a904360058d16820b002c65340f3801635d206fc00b1afd03560058a5881a3002c5b740c78016344204fc00b181d02560058ba680bf002c691405180163612024c00b19310026004809e806b002c0ba403181ae15340188055000e58341a18034801f003c0154035819200d4117803100aa1e8cb069457051a001c024805100be02543148146812b5a7c749816f0259017e5a98c59047e00da028c4a30bda1cd2024c0550f461b140084035806201546e7889100be002c2a6814f041d00c614c8ef100c250ec3a886e70a86)))) (q (q (ReplayFast.packedGroup 6 0x17c04d8c311e6a530a012c015037e01bc11380690aea243c48888c5105a041c059808d17b2053c2ff80250819023601f801f00de00540df82270aea244441681070166042c06d8035100e015429e808d012605dc0688675083e38642f886d108a60c844f39324811b007c0b8806f002a06fc1138575122220b429e80350346042c0f780db121e23bc33a93f10da211ec1e68e890992122c67b406f802a06fc01a8015003e040c08b85ff022e07ac0538f9e80d300540df801f035601a4081809b0eb6244449981170bfe3e7c61483cd039e049a034c015037e201c00f81ab0aea2444416810b01c201a402f8d0d1862107c3d280a3079a17fc7cf4069803e06ac01f8015037e15d4488882d02160384083890f118a01a4037808d0bfe101c0c380a7879a073a046c0cf02e206fc0d58575121622540d88c270cea073c29a930d048e333431b8b1b0e96198a037c0b3004901a600a8521007e06fc00f81ab0aea2444416810b01c2201c0348171035615d4488882d021607bc06d890f11de107c36883cd1f3e024ca9687b3099a33dc29a824680d31964a9781770cea061a012c01f077a015429a8190802b00fc00f80c1025a02a40d881ab19f600640408d1f0fbe187cb138d0718560054012841f261a14d40e78bd3048e01a414580a6804b030409681ab1a3e1f7cb138c2b0c3e341c04085ff14a63454afc81950e9200942819291081e1e941e6840b11962314418893100ea041caf9926f016e1064318862f009f19745e7888709022152012c7df0c3e02042ff88f911f62314477882d1266102c20680750216041caf9926f03de18c470a865d115e22ec59881ff07bd00569d0801f007e030467d80191a3e02a40d88025178e06ac09687df0c3e341cb138c2b0cea03f4040805500020e441bf930d2bf20a54021846116363a8c2f7806f0c7a06a43828015091a0424015808d07920d92021c20f026206da012c01f015206ac0608cfb025a00fc00c8d1f0fbe187c6839627185619d49d08abf009e1c14012804302f1009601f801f018204b40548cfb0032347c04081ab0fbe187c6839627185603f455f93a1009e1c1400a8b6d07c61184015827f01923cc401281a9066e4afcafc8cd3006e0b0c0bf8670815302f400f812d007e2f7c2a88d1f0fbe03045b6821f00fa33ec9d084c30bfe187cb138d071856031c19085af067237e4a3483cd1a2a02a41b6838306fe334c11d826d10de21ac436889f105e22544988409020e4e7421f95f2815300047a481a10151031e00f803f16da03045ef93a100fa00dc5d98389073902f600f812d007e2f7c2a88d1f01822db403e805519f64e842ff810100c2418a054c96506160902050c16902da034c0eb403f803e286401f8103025a024c09f81c102b6034201fc01f274228640f48bcb007e02840b98cfe807f007c05480c1168e33ec01f8b6c8153007c0d381eb274228640f48bcb0aea54b448787b312922844517804120c5024644880f8803f007c020811700bb01f45b240418102059a00fc01f00820ef42a093a10da600d400f85412c4207ec0fc87f92742119ca67809100820ef40638023015202f433787172c96158c09e8d710dca017205ec0c7003e1fe423385412c4207e405493a1299e085c04885ff00820ef4011855900c20494256847b2d1a070c06680bd00da030c2708161118503366868b671a061dcc27095728153533c10b8023023a58ac05483cd1e6e03ec2868d0c817b187c79b83cf0fbe344a048c01f017a031c01180a30fbe045c062801f00820eb407385b50c5e024428c851f19f20efc233811d115e33d467b865f25823cdc1e888270b0e236437c93c5019a103c3448ccc8123031c07380230146031c317801f008216d43ef8117018a0eb438985670a820efc23393a120c2377445788b519ea23cc32f92c11e6e13b441684c107a252e404840e78046028c3ef8117018a37cc2338cf4817b533c5ec401f803e33fc06380a1004634943ef8b71043e187c2338d0a803f4e840f48bcb018e007c83184eb08ce02f200fc1e91796031c8318b6509be007c5b440bd822e031467f939719e902a604d80890a3e03ba020c14103f2046c3fc804114ae279cb15404182364e8408881410792111421684430aee08b40fd81f90ff2008c05e814304861b9436b80e700821b74054803680831cb419c830b0081039e02e803501ce04f2020c339063e00d4020822f07ba16b412e86f08287127c6b893fd03ea06ba05ec1570f86050c25880170d2a1eac05e82fe82871b1436480108283046c2209620823704449d080c7023641049d185ff18d215dc71f411b82224e8c030891882234e8c08887f92742008c0fc81fb0aee046c216815713ce1f0c2e1804d094201c446a81d909de04f676e80348237031c9d081110aee07e410a8559207e0184822903d0ff2008c233811b024a410c3b9809b16e634342708f3707ae344a092c53b0caa08aa08dc117014633d43ef87731be50446088822d03ee1fe49d080c7004615dc08d8125088612ac39f8e371ae259ec10c82f100ca0d9c31b86490bfe418c83484e10462344a092d3a1018e008c820903f0bfe00d40518bd9169e147c01b8cf906724bd4178819a82371fe471a8e3905ea005a088c7f92c4204442548e348223031c9d09621094e41042ff8117018a) (ReplayFast.packedGroup 6 0x10618187e9006e13ac05c82211296027442d88a510ce221442089491eb6062c393901102ba1bcc18582491fd90096012803f8662000a012c601002e4e845e580370a760bd4174906f1fb640442db803d023e08e4431883b13fa3d9200fd3a10092007c3008bcb181a000c0128b47013a01fc4529023118a0d0444e840d0f421022012c003066250da010c081010601b200fc049000600d4012801f17964e8407a81fd265e00842ff81710082139ca1c803f175214dc07b404180061fb408c8b4717421f3c5ac85d1047602cc09b837f26ad00fe273943917362ea428e854d20d100860d28174803f00d400f80df00060754ad0401f804a0a7c010801f0132000c1978055168e000c2ff8bcb270a565c488836d105a24cc04895f300da020403c9305200100860128021055e2f2caf74025800608f4428402197960abc15982b10bfe000c09e89690fda0eacad08a3513f233ac01788a90232196c1b8882f27be01e200fc5ff007e1fb41d595a118ea229408c8d6510da0204a338ec680331914784401584fa06b2007c00f20fe43144aa90bc801f16cc0078ef508321dcc46b8035051621e414f89532311003e920886521f5000e001801f0986005400c8227046a06fc001800f0a3200842b98911105a089c04692c116ce139c67a4021801e153c28c8021002a00641138235037e115404685731216244447a882d126601d4085810703da00945b98b6b01a2267c5b28b130b964f6c03785ff2be602dca97862f009e1062012c03f003200541138519046a06fc2b98911105a042c070890b11ea11542a780210006139c0318cf90126309c2e580690cea11ec1f18ea3002e110400986e5029a12ca007c03f18ca008400a8019044e08d40df8003003e015401a829f014e19d49d0808d004a15cc835890b1222225447a882d0216041c0f680b30082139c0318cf90126172c9ed847b081e3c1c95185ed2d3a114c0fc807b00260f2c023800e80830064046801f002a089c11a81bf0ae62444416810701664e84001805501a22d942ff804320d2279c07440259cea139c1894021802e000c01f801f0dca130c29a870529363ebc5a589e71ae100660018015022e139c0364003807e006400a801f037e00940018c0d140615c4487884100a601040868bdd1a32293402e81ef16d601f40c2818b1d5a005c09b81b302720c84194802119620edc668405d821a098c0408cf8808300540df801f000630340128a030ae22444416805300ba010402e805f002a06fc00f8003181a00945018571121623d40a7929108f64f8c20780d500a62a3c0918911105a024c040810b01c2061c3d28ea3048101a65ec8c27025e33d202ec01f00ba11540b8405d811201a40298015037e007c0018c0d004a280c2b88911126620b448588f5121e231404d80792be617fc040840d1c2a01744578ed527c5026e1e68015037e007c0018c0d004a280c2b88911105a014c03a809b117e22ec46888af002a06fc00f8003181a00945018571122224cc03780a9006a0efc0989216815301542208449085e0efc907921b08323b8c859409b87b624842eb8310811301a400f8003181a00540df8025140615c4029890b11b201543558089013648ac9178441089218bc21792052172489c0768ee28137005400f8003181a014c04481bf004a280c2b8890b11b21aac034943f11ea33d45ec8c27252211ec7518ec7048209bc9d4406980a6005400f8003181a026c1e680a91a260054034800300a606fc00f8c0d004a280c2b88911105a243c420803f16e605bc03e8c932a1a058496080db064229240c28d0d04ea04dc3d2842d026502a60298003002a06fc00f80a9079a37e45b98b17078632e2054cc0d0137018c044c0811d1101ee13e8f3080a7000c0778015037e007c6068025140615c448588f50112026c948847b27c6103c081891112662434424803f014e115408b8c292be6049c3d283cd1d1201ecb1b8052814f007c0b84053832a16040de81cd026e1b94121404182ee038c64580d08007000c00f81b1004a005402081df03ce530c2ff8081121e244413188c5105a24cc06e840d00f235acaf94041800606c40128015037e15b44878911118a20b44998041021a346404485ff00de020403c8263081a03740294041802a079400a81bf0ada2444499882d000606c402e8079020630a406c81270082007c08180151d120f3410790be80f30204083405d802a06fc2b68911105a243c462805d0206017c04087492582042c0bb80db03da038406e8f25030e103c33a8465079a102c20385f900a5017600a81bf0ada2444499890b11ea17fc61495f32a5a197c02e8165013602fc093812100de206c9438b31083213f4a13847b08fa04d406185ed048101762ff952d0cb6197c2b6891112661c8448788c50102098c20681ed01ba3c94a0492971d71000e00f81b1004a00540df8117012628fc06280631cea33e43a480d902e2029c3178003022e0174049400388aa530c488882d00ea01e47928eb911ae2094001834880f307b40cc819704c601e4a094047812618bc00f817101b2309c08b813113ce011c054836d0eea236c2558b6500fa41b2054c1b10006019413c8383273a3332053c01f00aa0912037c5f70c621a0a02ec05d1d590096012806f011b020402e406f804a010408b4069837e)) (q (ReplayFast.packedGroup 6 0x8400087130772457c01c92bb10c6217c492800f05ea25bc020400fa742457c0c980230a262012006c3210516000c00680090d92003c00b812b05e20e2c25b8759096614d4735400f80121b242de93a11ce600d414f801705e208e4010885b10c64a1445b85dd009d00361458035053e4e8400b82f105e6494c02c823910b64a14006800f282e010a007c035053e4e8400f871701ca268c19b926102a5003600b82f3051600d414f93a1001a0cdc51c800f24c205541dc400f9ae204c43fc8739085a18ac9b3818e801b0a2c00b82f105e600341c5812b0642002c009842d0882003c23381450681003e00180930fda028c1b6819f114e24cc0458c0d0bfa30747a2800f0d3d004e00b838b05160bc4179800d01464e8492980590472216c442800306da0c84095819f114e24cc45488c9006a0a7c005813108ce10b42208341042e0c0c6fc801b004e004c1e583c9038a081c125822f0371009e00584f51456211c28f93051da6459a00dc093040a2fc418c92b88027024c6a08c1d1a5100369d0925300b208e4430892b006a0a7c00f833700420a4c006801324c24242009d3a105ae0b4c982842d26060fdc7fc400d80164e8405d906f20260dec832400b802e002c17482e7004e0a3401a829f0006004c14c801b00120114006898f05d200246b88035056e4bcc146829908721e94315817103a20b8cabe81f7089e5882006d3a1032601048af874d007a252c30d885b10c64a1441d928104ee003456a400b8026009c14c8009274244c4005801b004e00bc3748027002610e400493a1003600bc2e486b7006a44c415b804500060a64025802905aa18f4084824f019200aa017d3a10026002402280030532021406c84a70872582401494650aa600ec31f803304d6475c5db91c2805307740244027a742009c173925305d2004c004853b00b208e442f892510c224ac00d80f9008a064c4ba915e804f00d400d801300124e84898844307b900969d0826904ce4004982906e8037004c14b82e500120a541458035053e006c01d801da742095c13591d7260a45ca00dc01300060e241c5837d05da0b9400482c30e7e0cbc19880268027005c00d80130682006c009802f05ce00d401282b70bca5694755801d010d0096017801b00260184173803517f609043ac817080274e840178061003614ec2de82e703e2217c49288611256004c1858337003e505c02e87cd12ea017a00dc01b006a4e840018013005e01845e580af000e04ec36393b300a62d3c051803704220dd4545401b85a200d49d08003002600bc0308bcb000e271c38383ef00360154012804904ce00840ee8a8a804b00a4012862280a7004c0038003274200840008037162e0dd41ce8b0e8093000454b8036805f00bc00b4045a7420192020d3a10081010e9d0804f04d60112017c04300920ba40098035068235c49fe82e705d2376c25981bb2a3e4bd4abe802f092e0804979962a8087012418583370086018a024c01700921cfc029406380c6097c05a4063a7423d72020c04104d6127202fd3a12086097c8a4405da7423e02029c01f282e0062028c0610093006401fc6e50085004e01f801305da005a009c29500260b9400b4013802e0a5c2de828b1c9e00d442d829f250a22749d0804f00420124009404f9f7a410c7048ff680934bf40bd40138716004a023c04704ce427c8d9828b022a45a2023d3a11f7a410c08a828b1fed00669d08018808b488408290b68087007ca0b402581420c5401281488083435412f8fda807f0bac00b402f806a04f4101948c805303641ee402796e22c845d4891d16c1002603084411796009c4e39613001202142e180290ff208ac216844309ed00a60048027005e02141be8bcb01d6271c3e189a1263208240b694f9005100be5e58027138e002404787c314be268498c8707041205b4a7c94d100530cac0b84027802e2f2c39787370012170c2228129066e156402b88d500d6157c013837d09de00bc2848028805f2f2c09487370b862354004872f088a0cdc2ac805700d6157c013837d09de12c42858029979615642e181290e6e2354004872f088a0cdc02b806b0abe009c3e1828b006a074c4b481fb0439009e29d82ff053a00d413e81132a3e0112009c08f058602146ea837d015500263e18bcb13ce00d40988027095601ac01a80130e5e013400494cf06720aac10640278b8612ac4f38559006a063ca6881308013170c25084670012129cb1081f903f64e84013814d179201c2013c445085a119c2e184a72c4207ec0fb80b1004e2f24012c0130069008e014913e803f008401280172742007c01180350006086c0178221065e00dc1d583411142228c44a893f007e17fc11480410002320c14a838106fa027c92981890e9624749eb8f1d29e21df2020c37506e2027c2be8188807f4e840128003003e00bc197803706820c0c00b853b0442008c10d8035053e2f2c3e7906f0476010c0208051007e03c2021c32f04420eac45288411f6e043c01f80f2808314ec8378ced04f60ba4000877520e100fe110832f0f9e261403b8b590bb24aec42e8248805f008c001821b00da05d4112861f08ce2e2a012d3a1003e2f2c300802520e200fc01b853b20de00d40018341053e01040218775005e0a5414595528087000c036860100460254a9984671719) (q (ReplayFast.packedGroup 4 0x1414a828d0192035c0008097014a1b1403084ab002e29cc00c8011282e007c01a8e5f10b64a1400593a1053e019c930814b135e03fc4d64001800a036414682950166002c19080170012001c10b8003088a00340499417014652ec454884d00261b2417f813700020dd4108800e80034e8400091e5042207cc0c6401380060c84059804506ea0844016400d888a4e840108001001a1b2444e800f80164e8480490431fee2224822400d866e4e8438b9261113a018a004c005003e505c14a8bcb008a0364005803506821114031824b015a00c431b40058016001400b8009014a3bbc0284009800a4e841458035053e003400480611ce616f411c885b250a2274023400da742095c012801d006d00169d0800d053a003c00294170026005400380a300ba018c02f86c900b50056a0b80051796018a009c00d053a001400793a10012004c0038035014609f41598281004652b40228c0b0a7a18da009c009001a0a7400b8005001e002c9d0803504fe0a04001804507720d0467680130d8a0bd42e48041042606cc05082368027002400593a105fe008c02680a301960832007c00d053a002c9d0801f000e005c0028035004209f415980030002003c00486c900ae11d417f8ef3026e004c119853d01d2073a009c01503961744324400fa742) (ReplayFast.packedGroup 1 0x853b0016000c03080728007005c000853b0886002c14b8019007e0292000c00b2742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35637 : (runProg 6 (evenMask 217) (s35637,get4 s35637 0) p35637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h96 h100 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z6790,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R (R Z4380 u26 26) u96 96),Z7730,(R u79 Z747 79)⟩,⟨Z1834,Z5180,Z1834,Z1834⟩,⟨(R u20 Z2667 20),Z6043,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u20 Z160 20),Z3542,Z6917,(R u20 Z160 20)⟩,⟨(R u86 Z1053 86),Z4680,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2102,(R (R Z5548 u26 26) u100 100),Z2102,Z2102⟩,⟨(R Z2881 u24 24),Z6260,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3742,(R Z7164 u108 108),Z353⟩,⟨(R Z1340 u82 82),Z4894,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2318,(R (R Z5716 u96 96) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3045 127),Z6496,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z585,(R Z4006 u96 96),Z7458,Z585⟩,⟨Z1533,(R (R Z5020 u76 76) u100 100),Z1533,Z1533⟩,⟨(R u49 Z2514 49),Z5870,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z6668,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3376,Z6825,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4458,Z7766,(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),(R Z5432 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),(R Z6083 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,Z6973,(R u1 Z213 1)⟩,⟨Z1141,Z4726,Z1141,Z1141⟩,⟨(R u106 Z2171 106),(R Z5582 u26 26),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2917 49),Z6291,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,Z7324,(R u1 Z415 1)⟩,⟨Z1394,(R Z4919 u76 76),Z1394,Z1394⟩,⟨Z2364,(R Z5750 u96 96),Z2364,Z2364⟩,⟨Z3093,Z6547,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4080 u76 76) u96 96),(R Z7638 u108 108),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5052 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z5959,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3227,Z6695,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3434,Z6845,(R u18 (R u1 Z45 1) 18)⟩,⟨Z934,(R (R Z4516 u96 96) u100 100),Z7812,Z934⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5484,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2782 102),Z6128,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3647,(R Z7028 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4764,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2197,(R Z5615 u100 100),Z2197,Z2197⟩,⟨(R u113 Z2958 113),Z6348,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3848,Z7351,(R (R Z482 u26 26) u42 42)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z4974 u26 26) u76 76),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5781 u100 100),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3122 u108 108),Z6568,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z695,(R Z4146 u96 96),Z7663,Z695⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5109 u26 26),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2569 113),Z5989,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),Z6723,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R Z6874 u108 108),(R u65 Z116 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4550 u96 96),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u104 Z2004 104),(R Z5528 u26 26),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7108,(R u15 Z308 15)⟩,⟨Z1286,(R Z4853 u96 96),Z1286,Z1286⟩,⟨Z2251,(R Z5671 u100 100),Z2251,Z2251⟩,⟨Z3004,Z6455,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z519 15),Z3881,Z7396,(R u15 Z519 15)⟩,⟨Z1493,(R Z5000 u76 76),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5831,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,(R Z6612 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z723,Z4318,Z7693,Z723⟩,⟨Z1808,(R Z5145 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6016,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3267 63),Z6764,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z6808,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4398 u26 26),Z7738,(R u79 Z751 79)⟩,⟨(R Z1841 u40 40),Z5187,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2694 u100 100),Z6056,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3559,Z6922,(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,Z4690,Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z5563 u26 26),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6270,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3756,Z7171,(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,Z4903,Z1366,Z1366⟩,⟨Z2329,(R Z5729 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3056 127),(R Z6516 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z589,Z4026,Z7483,Z589⟩,⟨(R u86 Z1543 86),(R Z5033 u76 76),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2525 113),Z5875,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3210,(R Z6676 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z6829,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R Z4470 u96 96),Z7773,(R u15 Z768 15)⟩,⟨Z1911,(R Z5458 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6090,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z6980,(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4740 u76 76) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2181 106),(R Z5586 u26 26),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2927 49),Z6312,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,Z7331,(R u65 Z440 65)⟩,⟨(R u20 Z1402 20),(R Z4958 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5763 u100 100),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3097,(R Z6552 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),(R Z4098 u76 76),Z7642,(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5056 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z5968,Z2541,Z2541⟩,⟨(R u63 Z3233 63),Z6704,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z6852,(R u65 Z66 65)⟩,⟨(R Z943 u17 17),(R Z4532 u96 96),(R Z7846 u108 108),(R Z943 u17 17)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5503,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2791 102),Z6135,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3658,Z7035,(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z4815 u26 26) u96 96),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2211,Z5643,Z2211,Z2211⟩,⟨(R Z2986 u42 42),Z6416,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z491,Z3860,Z7360,Z491⟩,⟨Z1454,(R (R Z4978 u26 26) u76 76),Z1454,Z1454⟩,⟨(R u102 Z2389 102),(R Z5785 u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3127 63),(R Z6584 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z703,Z4158,(R Z7678 u108 108),Z703⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5114 u26 26),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2575 113),Z5994,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),Z6728,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z6878,(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4566 u100 100),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R (R Z5532 u26 26) u96 96) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3703,Z7118,(R u15 Z317 15)⟩,⟨Z1318,(R Z4857 u96 96),Z1318,Z1318⟩,⟨Z2261,Z5702,Z2261,Z2261⟩,⟨(R u106 Z3010 106),Z6472,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,Z7424,(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5006 u76 76) u96 96),Z1497,Z1497⟩,⟨Z2466,Z5853,Z2466,Z2466⟩,⟨Z3185,Z6620,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z730 15),(R Z4330 u100 100),(R Z7700 u108 108),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z5151 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6022,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),(R Z6774 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3342,Z6815,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4418 u26 26),Z7744,(R u79 Z755 79)⟩,⟨Z1885,Z5191,Z1885,Z1885⟩,⟨(R (R Z2698 u84 84) u100 100),Z6064,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3578,Z6929,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1110 86),Z4706,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2115 106),(R Z5574 u26 26),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6276 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3761,Z7297,(R u88 Z391 88)⟩,⟨Z1375,(R Z4909 u76 76),Z1375,Z1375⟩,⟨Z2343,(R Z5740 u96 96),Z2343,Z2343⟩,⟨(R u127 Z3063 127),Z6528,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4050 u76 76),(R Z7592 u108 108),(R u15 Z620 15)⟩,⟨(R Z1549 u96 96),(R Z5043 u76 76),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2529 113),Z5930,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R Z6682 u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z6834 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4494,(R Z7790 u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5463 u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2764,Z6098,Z2764,Z2764⟩⟩,⟨⟨Z244,Z3633,Z6992,Z244⟩,⟨(R u88 Z1158 88),(R Z4748 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5603 u96 96),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2940 113),(R Z6330 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7340,(R u65 Z449 65)⟩,⟨(R u20 Z1412 20),(R Z4964 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2377,(R Z5767 u100 100),Z2377,Z2377⟩,⟨Z3108,Z6558,Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4110 u76 76),Z7649,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5094,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5980,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3238 63),Z6711,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z6858 u108 108),Z88⟩,⟨Z963,(R Z4538 u96 96),Z963,Z963⟩,⟨(R u102 Z1969 102),(R (R Z5510 u26 26) u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2796 102),Z6147,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3665,Z7057,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1262,(R Z4822 u26 26),Z1262,Z1262⟩,⟨(R Z2237 u108 108),(R Z5658 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6432 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3866,Z7387,(R u106 Z503 106)⟩,⟨Z1470,(R Z4983 u76 76),Z1470,Z1470⟩,⟨(R u106 Z2393 106),Z5823,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3152 127),Z6595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z710,Z4172,Z7682,Z710⟩,⟨Z1782,(R Z5128 u100 100),Z1782,Z1782⟩,⟨(R u49 Z2596 49),Z5999,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3259 127),Z6736,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z6882,Z139⟩,⟨Z1037,(R Z4578 u100 100),Z1037,Z1037⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5538 u26 26) u96 96),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2849 127),Z6244,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,(R Z7132 u108 108),(R u79 Z331 79)⟩,⟨Z1326,(R Z4864 u100 100),Z1326,Z1326⟩,⟨(R Z2266 u42 42),Z5706,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6476 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3915,Z7430,(R u79 Z557 79)⟩,⟨Z1504,(R (R Z5010 u76 76) u96 96),Z1504,Z1504⟩,⟨Z2477,Z5858,Z2477,Z2477⟩,⟨Z3192,Z6628,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z737 15),Z4354,Z7710,(R u15 Z737 15)⟩,⟨Z1820,(R Z5155 u100 100),Z1820,Z1820⟩,⟨Z2645,Z6027,Z2645,Z2645⟩,⟨(R u127 Z3291 127),Z6778,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z6820,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4428 u96 96),(R Z7760 u108 108),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5421 u26 26) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),Z6078,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z6935,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4716,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2167 106),(R Z5578 u26 26),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u104 Z2902 104),Z6284,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3765,Z7305,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,(R Z4915 u76 76),Z1389,Z1389⟩,⟨Z2348,(R Z5746 u96 96),Z2348,Z2348⟩,⟨Z3086,Z6538,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z633 15),(R Z4070 u76 76),Z7633,(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z5954,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3221,(R Z6687 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3417,Z6838,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4506,Z7795,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R u102 Z1957 102),(R Z5469 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6108,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3641,(R Z7004 u108 108),(R Z268 u22 22)⟩,⟨Z1181,Z4756,Z1181,Z1181⟩,⟨Z2189,(R Z5607 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2952 113),Z6338,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,Z3832,Z7344,Z460⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z4968 u26 26) u76 76) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2381 106),(R Z5777 u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3118 u108 108),Z6563,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z691,Z4130,(R Z7655 u108 108),Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5103 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z5984,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z6719,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R Z6869 u108 108),(R u1 Z103 1)⟩,⟨(R Z967 u84 84),(R Z4543 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,(R Z5519 u26 26),Z1990,Z1990⟩,⟨Z2806,(R Z6152 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3680,Z7067,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1274,(R Z4838 u96 96),Z1274,Z1274⟩,⟨Z2247,(R Z5662 u96 96),Z2247,Z2247⟩,⟨(R u106 Z2997 106),Z6444,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z512,Z3875,Z7392,Z512⟩,⟨Z1482,(R Z4989 u76 76),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,Z4182,Z7687,Z719⟩,⟨Z1787,(R (R Z5138 u96 96) u100 100),Z1787,Z1787⟩,⟨(R u49 Z2607 49),(R Z6011 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3263 127),Z6744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3525,Z6891,(R u20 Z153 20)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4626,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5543 u26 26) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2859,Z6254,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3737,Z7142,(R u79 Z343 79)⟩,⟨(R Z1335 u82 82),Z4878,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2303,(R (R Z5712 u96 96) u100 100),Z2303,Z2303⟩,⟨(R u63 Z3030 63),Z6488,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z578,Z3978,Z7441,Z578⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5016 u76 76) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2503 u108 108),Z5863,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3197,Z6660,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),(R Z4370 u26 26),(R Z7723 u108 108),(R u79 Z743 79)⟩,⟨Z1827,Z5168,Z1827,Z1827⟩,⟨(R u20 Z2663 20),Z6032,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨(R u127 Z3296 127),Z6784,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z6791,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R Z4382 u26 26) u100 100),Z7731,(R u79 Z748 79)⟩,⟨Z1838,Z5181,Z1838,Z1838⟩,⟨Z2668,Z6051,Z2668,Z2668⟩⟩,⟨⟨(R u20 Z161 20),Z3543,Z6919,(R u20 Z161 20)⟩,⟨(R u86 Z1057 86),Z4682,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),(R (R Z5549 u26 26) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6262,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3745,(R Z7166 u108 108),(R Z374 u24 24)⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨Z2319,(R Z5726 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3049 127),Z6503,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R Z4007 u96 96),(R Z7463 u108 108),Z586⟩,⟨(R u86 Z1534 86),(R Z5030 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2515 49),Z5871,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z6672,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z6826,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4462,Z7767,(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),Z5439,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z6084 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R Z6977 u108 108),(R u65 Z221 65)⟩,⟨Z1142,Z4730,Z1142,Z1142⟩,⟨(R u106 Z2172 106),(R Z5583 u26 26),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,Z7326,(R u1 Z426 1)⟩,⟨(R u20 Z1399 20),(R Z4920 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5751 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3094,Z6548,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4082 u76 76) u100 100),Z7639,(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5053 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),Z5960,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3228,Z6700,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6846,(R u65 Z62 65)⟩,⟨Z935,(R Z4522 u96 96),Z7815,Z935⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5487,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2787 102),Z6130,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3652,(R Z7030 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,Z4767,Z1235,Z1235⟩,⟨Z2198,(R Z5616 u100 100),Z2198,Z2198⟩,⟨Z2961,Z6402,Z2961,Z2961⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3849,Z7352,(R (R Z483 u26 26) u42 42)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z4975 u26 26) u76 76),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2386 106),(R Z5782 u100 100),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3123 u108 108),Z6572,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z696,(R Z4147 u96 96),Z7664,Z696⟩,⟨(R Z1735 u38 38),(R Z5111 u26 26),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2570 113),Z5990,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),Z6725,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R Z6875 u108 108),(R u65 Z117 65)⟩,⟨(R u20 Z979 20),(R Z4551 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2009 104),(R Z5529 u26 26),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2821 63),Z6160,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,(R Z7113 u108 108),(R u15 Z309 15)⟩,⟨Z1287,(R Z4854 u96 96),Z1287,Z1287⟩,⟨Z2252,Z5681,Z2252,Z2252⟩,⟨(R u106 Z3005 106),Z6456,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z525 15),Z3882,Z7397,(R u15 Z525 15)⟩,⟨Z1494,(R Z5001 u76 76),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5832,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6615,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4322,Z7694,(R u15 Z726 15)⟩,⟨Z1809,(R Z5146 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z6018,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),Z6767,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z6809,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4400 u26 26),Z7739,(R u79 Z752 79)⟩,⟨(R Z1843 u40 40),Z5188,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2695 u84 84),Z6059,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3560,Z6924,(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4692,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5564 u26 26),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2886,Z6272,Z2886,Z2886⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3758,Z7294,(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,(R Z4906 u76 76),Z1369,Z1369⟩,⟨Z2338,(R Z5730 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3057 127),Z6519,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z590,Z4034,Z7567,Z590⟩,⟨(R u86 Z1544 86),(R Z5034 u76 76),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2526 113),Z5879,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3213,(R Z6678 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,Z6830,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R Z4472 u96 96),(R Z7787 u108 108),(R u79 Z786 79)⟩,⟨Z1923,(R Z5460 u96 96),Z1923,Z1923⟩,⟨Z2750,Z6091,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3619,Z6981,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R Z4741 u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2182 106),(R Z5587 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2929 49),Z6316,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7332,(R u65 Z441 65)⟩,⟨(R u20 Z1403 20),(R Z4960 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5764 u100 100),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3099,Z6554,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R Z4100 u76 76),Z7643,(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5088 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z5971,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),Z6706,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z6853,(R u65 Z68 65)⟩,⟨Z960,(R Z4534 u96 96),(R Z7847 u108 108),Z960⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5504,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2793 102),Z6136,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u86 Z285 86),Z3660,Z7053,(R u86 Z285 86)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z4816 u26 26) u100 100),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2212,Z5647,Z2212,Z2212⟩,⟨(R Z2987 u26 26),Z6420,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u106 Z492 106),Z3861,Z7361,(R u106 Z492 106)⟩,⟨Z1456,(R Z4979 u76 76),Z1456,Z1456⟩,⟨Z2390,(R Z5786 u100 100),Z2390,Z2390⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,Z4166,(R Z7679 u108 108),Z704⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5115,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2593 u82 82),Z5995,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3256 127),Z6729,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,Z6879,(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4568 u100 100),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5534 u26 26) u96 96),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3706,(R Z7123 u108 108),(R u15 Z318 15)⟩,⟨Z1320,(R Z4858 u96 96),Z1320,Z1320⟩,⟨Z2262,Z5703,Z2262,Z2262⟩,⟨(R u106 Z3011 106),(R Z6473 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,Z7425,(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5007 u76 76) u96 96),Z1499,Z1499⟩,⟨Z2467,Z5855,Z2467,Z2467⟩,⟨Z3186,Z6623,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z731 15),Z4338,Z7702,(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z5152 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6023,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),Z6775,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3345,Z6816,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4419 u26 26),Z7745,(R u79 Z757 79)⟩,⟨Z1886,Z5192,Z1886,Z1886⟩,⟨(R (R Z2699 u84 84) u100 100),Z6067,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z194,Z3579,Z6930,Z194⟩,⟨(R u86 Z1111 86),Z4708,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2116 106),(R Z5575 u26 26),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u104 Z2897 104),Z6278,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3762,Z7299,(R u104 Z392 104)⟩,⟨Z1376,(R (R Z4910 u76 76) u96 96),Z1376,Z1376⟩,⟨Z2344,(R Z5742 u96 96),Z2344,Z2344⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4062 u76 76),Z7593,(R u15 Z621 15)⟩,⟨Z1553,(R Z5044 u76 76),Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z5934 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3218,(R Z6683 u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3412,Z6835,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4498,Z7791,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5465 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2774 u38 38),Z6099,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3635,(R Z6996 u108 108),Z247⟩,⟨(R u88 Z1159 88),(R Z4749 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5604 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u113 Z2943 113),(R Z6332 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7341,(R u65 Z450 65)⟩,⟨Z1413,(R Z4965 u76 76),Z1413,Z1413⟩,⟨Z2378,(R Z5774 u100 100),Z2378,Z2378⟩,⟨Z3110,Z6559,Z3110,Z3110⟩⟩,⟨⟨Z688,(R Z4114 u76 76),Z7650,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z5981,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),Z6712,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,Z6859,(R u1 Z91 1)⟩,⟨(R Z964 u84 84),(R Z4539 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1975 102),(R (R Z5511 u26 26) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u86 Z2797 86),Z6148,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3666,Z7064,(R u86 Z290 86)⟩,⟨Z1264,(R Z4823 u26 26),Z1264,Z1264⟩,⟨(R Z2238 u108 108),(R Z5659 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6436,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3868,(R Z7388 u108 108),(R u106 Z504 106)⟩,⟨Z1471,(R Z4986 u76 76),Z1471,Z1471⟩,⟨(R u102 Z2394 102),Z5824,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3153 127),Z6596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,Z4174,Z7683,Z714⟩,⟨Z1783,Z5134,Z1783,Z1783⟩,⟨(R u49 Z2597 49),Z6000,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3260 127),Z6737,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z6883,Z141⟩,⟨Z1038,(R Z4582 u100 100),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5539 u26 26) u96 96),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2850 127),Z6246,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3729,Z7133,(R u79 Z335 79)⟩,⟨Z1327,(R Z4865 u100 100),Z1327,Z1327⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨(R u63 Z3023 63),Z6480,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,(R Z3931 u96 96),Z7431,Z567⟩,⟨Z1510,(R (R Z5011 u76 76) u96 96),Z1510,Z1510⟩,⟨(R Z2478 u40 40),Z5859,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3194,(R Z6654 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z739 15),Z4358,Z7711,(R u15 Z739 15)⟩,⟨Z1821,(R Z5156 u100 100),Z1821,Z1821⟩,⟨Z2647,Z6028,Z2647,Z2647⟩,⟨(R u127 Z3292 127),Z6781,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z6821,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4430 u100 100),(R Z7761 u108 108),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5423 u26 26),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6079,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,Z6938,(R u1 Z201 1)⟩,⟨(R u86 Z1122 86),Z4718,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2168 106),(R Z5579 u26 26),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6286,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3773,Z7306,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1390,(R Z4916 u76 76),Z1390,Z1390⟩,⟨Z2351,(R Z5747 u96 96),Z2351,Z2351⟩,⟨Z3087,Z6539,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),(R Z4072 u76 76),Z7634,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5049 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z5955,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3224,(R Z6688 u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z6839,(R u1 Z42 1)⟩,⟨Z917,Z4510,(R Z7808 u108 108),Z917⟩,⟨(R u102 Z1958 102),(R Z5470 u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6112,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3642,Z7006,(R Z269 u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4757 u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2191,(R Z5609 u100 100),Z2191,Z2191⟩,⟨(R u113 Z2953 113),Z6343,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,Z3842,Z7345,Z470⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z4969 u26 26) u76 76) u100 100),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u102 Z2382 102),(R Z5778 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3119,Z6564,Z3119,Z3119⟩⟩,⟨⟨Z692,(R Z4134 u26 26),Z7656,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5104 u26 26) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5985,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3248 127),Z6720,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z6870,(R u1 Z104 1)⟩,⟨Z969,(R Z4544 u96 96),Z969,Z969⟩,⟨(R Z1998 u40 40),(R Z5520 u26 26),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2808 63),Z6155,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3683,Z7070,Z300⟩,⟨Z1282,Z4848,Z1282,Z1282⟩,⟨Z2248,(R Z5667 u100 100),Z2248,Z2248⟩,⟨(R u106 Z3001 106),Z6448,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3878,Z7393,(R u15 Z513 15)⟩,⟨Z1490,(R Z4990 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5828,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,Z4186,Z7688,Z720⟩,⟨Z1788,(R Z5140 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R Z6012 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3264,Z6745,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3536,(R Z6896 u108 108),(R u20 Z157 20)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4638,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2083,(R (R Z5545 u26 26) u100 100),Z2083,Z2083⟩,⟨Z2860,Z6255,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7149,(R u79 Z344 79)⟩,⟨(R Z1336 u82 82),Z4879,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2304,(R (R Z5713 u96 96) u100 100),Z2304,Z2304⟩,⟨(R u63 Z3031 63),Z6490,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,Z3990,Z7444,Z579⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5017 u76 76) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z5864,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6662,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z744 79),(R Z4374 u26 26),(R Z7724 u108 108),(R u79 Z744 79)⟩,⟨Z1828,Z5171,Z1828,Z1828⟩,⟨Z2664,Z6038,Z2664,Z2664⟩,⟨(R Z3316 u96 96),Z6785,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z6806,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R Z4384 u26 26) u100 100),(R Z7736 u108 108),(R u79 Z749 79)⟩,⟨(R Z1839 u40 40),Z5182,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2678,Z6054,Z2678,Z2678⟩⟩,⟨⟨Z163,Z3553,Z6920,Z163⟩,⟨(R u86 Z1058 86),Z4686,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),(R (R Z5550 u26 26) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6263,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3746,Z7168,(R Z375 u40 40)⟩,⟨Z1343,Z4899,Z1343,Z1343⟩,⟨Z2321,(R Z5727 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3050 127),Z6504,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z587,(R Z4008 u96 96),Z7465,Z587⟩,⟨(R u86 Z1535 86),(R Z5031 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2518 49),Z5872,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R Z6674 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,Z6827,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4464,Z7768,(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R Z5443 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),Z6087,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,Z6978,(R u65 Z226 65)⟩,⟨Z1145,(R Z4733 u76 76),Z1145,Z1145⟩,⟨(R u106 Z2179 106),(R Z5584 u26 26),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2921 49),Z6310,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,Z7328,(R u65 Z434 65)⟩,⟨Z1400,(R (R Z4955 u76 76) u96 96),Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5752 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3095,(R Z6550 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4084 u76 76) u100 100),Z7640,(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z5054 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2539 113),Z5966,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3229,Z6702,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,Z6847,(R u65 Z63 65)⟩,⟨Z936,(R Z4524 u96 96),(R Z7843 u108 108),Z936⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5495,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u86 Z2788 86),Z6131,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3654,Z7031,(R u86 Z276 86)⟩,⟨Z1247,(R Z4802 u96 96),Z1247,Z1247⟩,⟨Z2203,Z5627,Z2203,Z2203⟩,⟨Z2965,Z6410,Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3854,Z7358,(R (R Z484 u26 26) u42 42)⟩,⟨Z1447,(R (R Z4976 u26 26) u76 76),Z1447,Z1447⟩,⟨(R u106 Z2387 106),(R Z5783 u100 100),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨Z697,(R Z4148 u96 96),Z7666,Z697⟩,⟨(R Z1736 u42 42),(R Z5112 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2572 113),Z5991,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R Z6726 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z6876 u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z980 20),(R Z4552 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2029,(R Z5530 u26 26),Z2029,Z2029⟩,⟨(R u63 Z2824 63),Z6163,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3699,Z7115,(R u15 Z314 15)⟩,⟨Z1315,(R Z4855 u96 96),Z1315,Z1315⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨(R u106 Z3007 106),Z6460,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3883,Z7415,(R u15 Z530 15)⟩,⟨Z1495,(R (R (R Z5002 u76 76) u96 96) u100 100),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5833,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3182,Z6616,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z727 15),(R Z4326 u96 96),Z7695,(R u15 Z727 15)⟩,⟨Z1811,(R Z5147 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2624 113),Z6019,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),Z6768,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z6813 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4406 u26 26),Z7740,(R u79 Z753 79)⟩,⟨(R Z1844 u40 40),Z5189,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6062,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3575,(R Z6927 u108 108),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4694,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5565 u26 26),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u104 Z2891 104),(R Z6274 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3759,Z7295,(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,(R (R Z4907 u26 26) u76 76),Z1370,Z1370⟩,⟨Z2339,(R Z5731 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3061 127),Z6524,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z591,Z4042,(R Z7573 u108 108),Z591⟩,⟨Z1545,(R Z5035 u76 76),Z1545,Z1545⟩,⟨(R u113 Z2527 113),Z5890,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R Z6679 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z6831,Z35⟩,⟨(R u79 Z788 79),(R Z4474 u100 100),(R Z7788 u108 108),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5461 u96 96),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2753,Z6092,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3620,(R Z6987 u108 108),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z4743 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5597,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u49 Z2930 49),Z6320,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,Z7333,(R u65 Z446 65)⟩,⟨Z1404,(R Z4962 u76 76),Z1404,Z1404⟩,⟨(R u106 Z2375 106),(R Z5765 u100 100),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3101,Z6555,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R Z4106 u76 76),(R Z7647 u108 108),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z5972,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),Z6707,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,Z6854,(R u65 Z70 65)⟩,⟨Z961,(R Z4535 u96 96),Z7850,Z961⟩,⟨(R u102 Z1967 102),Z5505,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u86 Z2794 86),Z6139,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3661,Z7055,(R u86 Z287 86)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z4820 u26 26),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2214,(R (R Z5653 u96 96) u100 100),Z2214,Z2214⟩,⟨(R (R Z2988 u26 26) u42 42),Z6428,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3863,Z7375,(R u106 Z495 106)⟩,⟨Z1464,(R (R Z4980 u76 76) u96 96),Z1464,Z1464⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5787 u100 100),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3140 63),Z6590,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,Z4168,(R Z7680 u108 108),Z708⟩,⟨Z1765,(R Z5116 u96 96),Z1765,Z1765⟩,⟨Z2594,Z5996,Z2594,Z2594⟩,⟨(R u127 Z3257 127),Z6730,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,Z6880,(R u65 Z129 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4574 u100 100),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2064 104),(R (R Z5536 u26 26) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),Z6236,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3716,Z7125,(R u15 Z320 15)⟩,⟨Z1321,(R Z4862 u100 100),Z1321,Z1321⟩,⟨(R Z2263 u42 42),Z5704,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3013,(R Z6474 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z555 79),Z3895,Z7426,(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5008 u76 76) u96 96),Z1500,Z1500⟩,⟨(R Z2475 u40 40),Z5856,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3189,Z6624,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z732 15),Z4346,Z7704,(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5153 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6024,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),Z6776,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6818,(R u65 Z21 65)⟩,⟨Z758,Z4422,Z7755,Z758⟩,⟨(R Z1892 u38 38),(R Z5418 u26 26),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,Z6068,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z6931,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4710,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2121,(R Z5576 u26 26),Z2121,Z2121⟩,⟨(R u88 Z2898 88),Z6280,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3763,Z7303,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R (R Z4911 u76 76) u100 100),Z1381,Z1381⟩,⟨Z2345,(R Z5743 u96 96),Z2345,Z2345⟩,⟨Z3075,Z6535,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4066 u26 26) u76 76),(R Z7600 u108 108),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5045 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z5942,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3219,(R Z6684 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z6836,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,Z7793,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5467 u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2775 u22 22),Z6100,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3637,Z6997,Z249⟩,⟨(R u88 Z1161 88),(R Z4750 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2187 106),(R Z5605 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2946 113),Z6335,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,Z7342,(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),(R (R Z4966 u26 26) u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5775 u100 100),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3112,Z6560,Z3112,Z3112⟩⟩,⟨⟨Z689,(R Z4116 u76 76),Z7651,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5101,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z5982,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),Z6713,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z6860,(R u1 Z92 1)⟩,⟨(R Z965 u84 84),(R Z4540 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,(R Z5515 u26 26),Z1977,Z1977⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6150 u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3668,Z7065,(R u102 Z291 102)⟩,⟨Z1267,(R Z4824 u26 26),Z1267,Z1267⟩,⟨(R Z2240 u108 108),(R Z5660 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2992,Z6440,Z2992,Z2992⟩⟩,⟨⟨(R u106 Z505 106),Z3873,(R Z7389 u108 108),(R u106 Z505 106)⟩,⟨Z1479,(R Z4987 u76 76),Z1479,Z1479⟩,⟨Z2401,Z5825,Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z6599,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,Z4176,Z7684,Z716⟩,⟨Z1785,Z5135,Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z6006,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3261 127),Z6738,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3522,Z6885,(R u20 Z147 20)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4584 u100 100),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5540 u26 26) u96 96),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2852 127),Z6248,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,Z7134,(R u79 Z340 79)⟩,⟨Z1330,(R Z4867 u100 100),Z1330,Z1330⟩,⟨Z2300,(R (R Z5709 u96 96) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z6482,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,Z3959,Z7433,Z568⟩,⟨Z1516,(R (R Z5013 u76 76) u100 100),Z1516,Z1516⟩,⟨(R Z2479 u40 40),Z5860,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3195,(R Z6656 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),Z4362,Z7720,(R u15 Z741 15)⟩,⟨Z1822,Z5166,Z1822,Z1822⟩,⟨(R u20 Z2654 20),Z6030,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3293 127),Z6782,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z6823,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4450,(R Z7762 u108 108),(R u15 Z762 15)⟩,⟨Z1897,(R Z5429 u26 26),Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,Z6960,(R u1 Z206 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4720,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2169 106),(R Z5580 u26 26),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6288,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,Z3774,Z7321,Z406⟩,⟨Z1392,(R Z4917 u76 76),Z1392,Z1392⟩,⟨Z2352,(R Z5748 u96 96),Z2352,Z2352⟩,⟨Z3088,Z6540,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4078 u76 76) u96 96),Z7635,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5050 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5956,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3225,Z6690,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3420,(R Z6843 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 Z922 20),(R (R Z4514 u96 96) u100 100),(R Z7809 u108 108),(R u20 Z922 20)⟩,⟨(R u102 Z1959 102),(R Z5471 u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6119,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3644,Z7013,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4758 u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2192,(R Z5613 u100 100),Z2192,Z2192⟩,⟨(R u113 Z2955 113),Z6344,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3845,Z7349,(R Z480 u26 26)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z4971 u26 26) u76 76),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u102 Z2383 102),(R Z5779 u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3120 u108 108),Z6566,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z693,Z4138,Z7657,Z693⟩,⟨Z1712,(R (R Z5105 u26 26) u100 100),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5986,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3249 127),Z6721,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z113,Z3489,Z6871,Z113⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4546 u96 96),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z2001 u40 40),(R (R Z5521 u26 26) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),Z6156,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3684,Z7080,(R u15 Z302 15)⟩,⟨Z1283,(R (R Z4849 u96 96) u100 100),Z1283,Z1283⟩,⟨Z2249,(R Z5668 u100 100),Z2249,Z2249⟩,⟨Z3002,Z6450,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z517 15),Z3879,Z7394,(R u15 Z517 15)⟩,⟨Z1491,(R (R Z4991 u76 76) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5829,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6610 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z721,Z4188,Z7691,Z721⟩,⟨Z1789,(R Z5143 u96 96),Z1789,Z1789⟩,⟨Z2619,Z6013,Z2619,Z2619⟩,⟨(R u63 Z3265 63),Z6746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3539,Z6897,(R u20 Z158 20)⟩,⟨(R u86 Z1051 86),Z4646,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2095,(R (R Z5546 u26 26) u100 100),Z2095,Z2095⟩,⟨Z2870,Z6256,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7150,(R u79 Z346 79)⟩,⟨(R Z1338 u82 82),Z4890,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2316,(R (R Z5714 u96 96) u100 100),Z2316,Z2316⟩,⟨(R u63 Z3036 63),Z6494,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z580,Z3998,Z7449,Z580⟩,⟨(R u86 Z1531 86),(R (R Z5018 u76 76) u100 100),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2510 49),Z5867,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,Z6664,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4378 u26 26) u96 96),(R Z7726 u108 108),(R u79 Z745 79)⟩,⟨Z1832,Z5178,Z1832,Z1832⟩,⟨(R u20 Z2665 20),Z6039,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3317,(R Z6788 u108 108),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,Z6807,(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R Z4390 u26 26),Z7737,(R u79 Z750 79)⟩,⟨(R Z1840 u40 40),Z5184,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2684,Z6055,Z2684,Z2684⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3557,Z6921,(R (R Z188 u76 76) u84 84)⟩,⟨Z1065,Z4688,Z1065,Z1065⟩,⟨(R Z2107 u42 42),(R Z5562 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6264,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3749,Z7170,(R (R Z376 u24 24) u40 40)⟩,⟨Z1362,Z4900,Z1362,Z1362⟩,⟨Z2327,(R Z5728 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3051 127),(R Z6514 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z588,(R Z4010 u100 100),Z7467,Z588⟩,⟨Z1536,(R Z5032 u76 76),Z1536,Z1536⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5874,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3209,(R Z6675 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z6828,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4466,(R Z7771 u108 108),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),(R (R Z5454 u96 96) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),Z6088,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,Z6979,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R Z4737 u26 26) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2180 106),(R Z5585 u26 26),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2926 49),Z6311,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7330,(R u65 Z437 65)⟩,⟨Z1401,(R (R Z4956 u76 76) u100 100),Z1401,Z1401⟩,⟨(R Z2372 u38 38),(R Z5762 u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3096,(R Z6551 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R Z4090 u76 76),Z7641,(R u79 Z657 79)⟩,⟨Z1629,(R Z5055 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z5967,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3232 63),Z6703,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z6851 u108 108),(R u65 Z65 65)⟩,⟨Z937,(R Z4530 u96 96),(R Z7844 u108 108),Z937⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5499,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6132,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3656,Z7034,(R u86 Z281 86)⟩,⟨Z1248,(R Z4814 u26 26),Z1248,Z1248⟩,⟨Z2204,Z5628,Z2204,Z2204⟩,⟨Z2966,Z6412,Z2966,Z2966⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3858,Z7359,(R (R Z485 u26 26) u42 42)⟩,⟨Z1452,(R (R Z4977 u26 26) u76 76),Z1452,Z1452⟩,⟨(R u102 Z2388 102),(R Z5784 u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3125 63),(R Z6583 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z702,(R Z4150 u100 100),(R Z7673 u108 108),Z702⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5113 u26 26),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2573 113),Z5992,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),Z6727,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R Z6877 u108 108),(R u65 Z126 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4558 u100 100),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5531 u26 26),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2826 63),Z6164,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3701,Z7116,(R u15 Z315 15)⟩,⟨Z1317,(R Z4856 u96 96),Z1317,Z1317⟩,⟨Z2260,Z5698,Z2260,Z2260⟩,⟨(R u106 Z3008 106),Z6464,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,Z7419,(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5004 u76 76) u96 96),Z1496,Z1496⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,⟨Z3183,Z6618,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z728 15),(R Z4328 u96 96),Z7696,(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R Z5149 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6020,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),Z6769,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3327,Z6814,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z754 79),(R Z4408 u26 26),(R Z7743 u108 108),(R u79 Z754 79)⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u100 100),Z6063,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3577,Z6928,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4696,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2113 106),(R Z5573 u26 26),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u88 Z2892 88),(R Z6275 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3760,Z7296,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1371,(R Z4908 u76 76),Z1371,Z1371⟩,⟨Z2342,(R Z5739 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3062 127),Z6527,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,Z4046,Z7585,Z618⟩,⟨(R u86 Z1546 86),(R Z5042 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2528 113),Z5891,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3216,(R Z6680 u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,Z6833,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4482,(R Z7789 u108 108),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5462 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2755,Z6095,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z6989,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z4747 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5598 u96 96) u100 100),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u49 Z2932 49),Z6328,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3827,(R Z7338 u108 108),(R u65 Z447 65)⟩,⟨(R u20 Z1411 20),(R Z4963 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u102 Z2376 102),(R Z5766 u100 100),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3106,Z6556,Z3106,Z3106⟩⟩,⟨⟨Z669,(R Z4108 u76 76),Z7648,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5091 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z5978,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),Z6708,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3458,Z6855,(R Z87 u82 82)⟩,⟨Z962,(R Z4536 u96 96),Z7852,Z962⟩,⟨(R u102 Z1968 102),(R Z5509 u26 26),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6140,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3663,Z7056,(R u102 Z288 102)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4821 u26 26),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2236 u108 108),(R Z5655 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6430 u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z502,Z3864,Z7376,Z502⟩,⟨Z1465,(R (R Z4981 u76 76) u100 100),Z1465,Z1465⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5788 u100 100),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3151 127),Z6592,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,Z4170,(R Z7681 u108 108),Z709⟩,⟨Z1770,(R Z5127 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2595 49),Z5998,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3258 127),Z6732,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,Z6881,(R u65 Z130 65)⟩,⟨Z1023,(R Z4576 u100 100),Z1023,Z1023⟩,⟨(R u104 Z2065 104),(R (R Z5537 u26 26) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z6242,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3719,Z7128,(R u79 Z328 79)⟩,⟨Z1324,(R Z4863 u100 100),Z1324,Z1324⟩,⟨(R Z2264 u42 42),Z5705,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3018,(R Z6475 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z3903,(R Z7429 u108 108),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5009 u76 76) u96 96),Z1503,Z1503⟩,⟨(R Z2476 u40 40),Z5857,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3191,Z6627,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z735 15),Z4350,Z7709,(R u15 Z735 15)⟩,⟨Z1817,(R Z5154 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6026,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),Z6777,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z6819,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4426 u96 96),(R Z7759 u108 108),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R Z5420 u26 26) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),Z6071,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3591,Z6934,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4714,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2135,(R Z5577 u26 26),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6282,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z396 88),Z3764,Z7304,(R u88 Z396 88)⟩,⟨Z1388,(R Z4913 u76 76),Z1388,Z1388⟩,⟨Z2347,(R Z5744 u96 96),Z2347,Z2347⟩,⟨Z3085,Z6536,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4068 u26 26) u76 76),Z7602,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z5943,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,(R Z6686 u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z6837,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4502,Z7794,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5468 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6106,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3639,Z6998,Z258⟩,⟨(R u88 Z1162 88),(R Z4754 u26 26),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5606 u96 96),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2947 113),Z6336,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z3831,Z7343,Z459⟩,⟨Z1424,(R (R Z4967 u26 26) u76 76),Z1424,Z1424⟩,⟨(R u106 Z2380 106),(R Z5776 u100 100),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3115,Z6562,Z3115,Z3115⟩⟩,⟨⟨Z690,(R Z4118 u76 76),Z7654,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5102 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5983,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3245 63),Z6715,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z6861,(R u1 Z100 1)⟩,⟨(R Z966 u84 84),(R Z4542 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,(R Z5518 u26 26),Z1989,Z1989⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6151 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3670,Z7066,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1273,(R Z4825 u26 26),Z1273,Z1273⟩,⟨Z2241,(R Z5661 u96 96),Z2241,Z2241⟩,⟨(R u106 Z2994 106),Z6443,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z506 u76 76),Z3874,(R Z7391 u108 108),(R Z506 u76 76)⟩,⟨Z1480,(R Z4988 u76 76),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5826,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6600,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z718,Z4178,Z7685,Z718⟩,⟨Z1786,Z5136,Z1786,Z1786⟩,⟨(R u49 Z2606 49),Z6008,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3262 127),Z6739,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z148,Z3524,Z6889,Z148⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4586 u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 Z2076 104),(R (R Z5541 u26 26) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,Z6250,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3735,Z7136,(R u79 Z341 79)⟩,⟨Z1333,Z4877,Z1333,Z1333⟩,⟨Z2301,(R (R Z5711 u96 96) u100 100),Z2301,Z2301⟩,⟨(R u63 Z3025 63),Z6484,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z569,(R Z3974 u76 76),Z7440,Z569⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5015 u76 76) u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u104 Z2495 104),Z5862,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3196,Z6659,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),Z4366,Z7722,(R u79 Z742 79)⟩,⟨Z1826,Z5167,Z1826,Z1826⟩,⟨(R u20 Z2660 20),Z6031,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨(R u127 Z3295 127),Z6783,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R Z6824 u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4454,Z7763,(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5430 u26 26),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6082 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,Z6972,(R u1 Z207 1)⟩,⟨Z1129,Z4722,Z1129,Z1129⟩,⟨(R u106 Z2170 106),(R Z5581 u26 26),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2912,Z6290,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3792,Z7322,(R u1 Z414 1)⟩,⟨Z1393,(R Z4918 u76 76),Z1393,Z1393⟩,⟨Z2358,(R Z5749 u96 96),Z2358,Z2358⟩,⟨Z3091,Z6546,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4079 u76 76) u96 96),Z7637,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5051 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z5958,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3226,Z6692,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z6844,(R u1 Z44 1)⟩,⟨(R u20 Z924 20),(R (R Z4515 u96 96) u100 100),(R Z7811 u108 108),(R u20 Z924 20)⟩,⟨(R u102 Z1960 102),(R Z5472 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,Z6120,Z2781,Z2781⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3645,(R Z7027 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4763,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2193,(R Z5614 u100 100),Z2193,Z2193⟩,⟨(R u113 Z2956 113),Z6347,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3847,Z7350,(R Z481 u42 42)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4973 u26 26) u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2384,(R Z5780 u100 100),Z2384,Z2384⟩,⟨(R Z3121 u108 108),Z6567,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z694,Z4142,(R Z7662 u108 108),Z694⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5107 u26 26),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2568 113),Z5988,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z6722,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z6872,(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4548 u96 96),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2002 u40 40),(R (R Z5522 u26 26) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6158,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3686,Z7107,(R u15 Z305 15)⟩,⟨Z1285,(R Z4851 u96 96),Z1285,Z1285⟩,⟨Z2250,(R Z5669 u100 100),Z2250,Z2250⟩,⟨(R u106 Z3003 106),Z6454,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3880,Z7395,(R u15 Z518 15)⟩,⟨Z1492,(R (R Z4992 u76 76) u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5830,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6611 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z722,(R Z4314 u26 26),(R Z7692 u108 108),Z722⟩,⟨Z1791,(R Z5144 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2621 113),Z6014,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),Z6747,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z159,Z3540,Z6898,Z159⟩,⟨(R u86 Z1052 86),Z4678,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,(R (R Z5547 u26 26) u100 100),Z2096,Z2096⟩,⟨(R Z2880 u40 40),Z6258,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3741,(R Z7163 u108 108),Z349⟩,⟨(R Z1339 u82 82),Z4892,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2317,(R (R Z5715 u96 96) u100 100),Z2317,Z2317⟩,⟨(R u63 Z3037 63),Z6495,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z581,Z4002,Z7450,Z581⟩,⟨Z1532,(R (R Z5019 u76 76) u100 100),Z1532,Z1532⟩,⟨(R u49 Z2511 49),Z5869,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,Z6667,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4379 u26 26) u96 96),Z7727,(R u79 Z746 79)⟩,⟨Z1833,Z5179,Z1833,Z1833⟩,⟨(R u20 Z2666 20),Z6040,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3318,Z6789,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35637 ok35637)
