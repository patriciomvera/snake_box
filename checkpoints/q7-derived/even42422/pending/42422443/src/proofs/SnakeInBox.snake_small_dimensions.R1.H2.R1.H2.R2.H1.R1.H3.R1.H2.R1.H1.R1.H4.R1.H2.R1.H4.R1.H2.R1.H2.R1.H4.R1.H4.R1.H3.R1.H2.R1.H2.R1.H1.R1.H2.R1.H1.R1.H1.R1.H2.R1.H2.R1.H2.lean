import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342701) (lf 1062970465587003428) (lf 90117)) (node (lf 1035927981128999074) (lf 9297933724652820332584) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129756332376260) (lf 122609505796108) (lf 129756332376260) (lf 129756332376260)) (node (lf 13724936103172250681444) (lf 828737101985251336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 92368641532038) (lf 105564055797824) (lf 7453367412465659838520) (lf 92368641532038)) (node (lf 7583686701) (lf 9150449846254446313516) (lf 7583686701) (lf 7583686701)) (node (lf 14832836757) (lf 122609103093796) (lf 14832836757) (lf 14832836757)) (node (lf 68727732084829) (lf 97859890610188) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 8117513257211776352326) (lf 14161207443)) (node (lf 136352328261814) (lf 136353267253326) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 909828286174543928) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 120960775323660) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 119854284357656) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 138546787516512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976939) (lf 1062960569982378058) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 1062940778772611108) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3473785) (lf 972885282792177702) (lf 1597575)) (node (lf 12416524455) (lf 138549740404776) (lf 12416524455) (lf 12416524455)) (node (lf 131405532684431) (lf 105013292859412) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 7748398197666958622728) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 79171279847440) (lf 8707773031077955321912) (lf 9887580933094851559428)) (node (lf 7583834129) (lf 12214255662) (lf 7583834129) (lf 7583834129)) (node (lf 47834326425623) (lf 1004400584578973734) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719085) (lf 1062940778772611084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 92365419511832) (lf 9003002010946742485066) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 864791190456238134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1004418178241675324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1098959680723779604) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 7084324429206577840156) (lf 1319055) (lf 1319055)) (node (lf 5302181895) (lf 1004400582565707784) (lf 5302181895) (lf 5302181895)) (node (lf 1941613) (lf 118761349439570) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 990889780730806308) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 94568939094040) (lf 972878685990748202) (lf 4630814725)) (node (lf 3020251173) (lf 9298122875837170237480) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 1004413777510744084) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122617) (lf 8117414143935113560072) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706443) (lf 774698308261478416) (lf 7674728343549600366652) (lf 13892706443)) (node (lf 1499191) (lf 105560632983598) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1099000915765919782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 990893079265738764) (lf 1056863) (lf 1056863))) (node (node (lf 10330428896601853558792) (lf 117653515911192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021037) (lf 1135009369001164858) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 118760409915460) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8117396136133673811988) (lf 3490073) (lf 3490073))) (node (node (lf 4362346525) (lf 138548935098396) (lf 4362346525) (lf 4362346525)) (node (lf 5436383241) (lf 118756383383560) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 134154915053663) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 945859281344233508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 376867) (lf 1098997067743658026) (lf 13355835527)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 1099000914557960212) (lf 16309182611) (lf 16309182611)) (node (lf 9445854497302812229816) (lf 9002947931467330224136) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114359947894926) (lf 136349106503696) (lf 972888583340376132) (lf 114359947894926)) (node (lf 31339772715033) (lf 105565599039546) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846489067610) (lf 1004410480989077554) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056415) (lf 1062958370958917644) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 100062001020952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1135012667536048192) (lf 1581247) (lf 1581247)) (node (lf 1892551) (lf 1004423676470984774) (lf 1892551) (lf 1892551)) (node (lf 3211559) (lf 7748569341049868779540) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 981870487116922908) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 14965571596) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 118756382703624) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 118760812396580) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 7453250308979743342630) (lf 155655)) (node (lf 1384489) (lf 92365419561000) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 122609640030220) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768868) (lf 936823494652755976) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 2885787659) (lf 117658683703382) (lf 8707746009480191049784) (lf 2885787659)) (node (lf 4362461201) (lf 9150512896649229615148) (lf 4362461201) (lf 4362461201)) (node (lf 16443482309) (lf 115455096930340) (lf 16443482309) (lf 16443482309)) (node (lf 70926889492541) (lf 108856349065228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7748434236364146507923) (lf 981870486713761816) (lf 1098997069622706246) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 14630518874) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695248) (lf 1004418177973239864) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018049) (lf 1098999263142838284) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651873428) (lf 136347495825432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 105012487356424) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 945870277333106768) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 909820588183601188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3391869) (lf 7748569350945473429542) (lf 1597587)) (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 1004393986301149204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 9002812823478508863496) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997286160605188) (lf 85771570872336) (lf 8117504242315940200504) (lf 9887652997286160605188)) (node (lf 32439284424723) (lf 14362001454) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415315) (lf 882796792805621798) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224522429) (lf 936842186350477324) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642899) (lf 11543085080) (lf 9002956978249003581520) (lf 14429642899)) (node (lf 35738222026781) (lf 963870383332311094) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 891820491177246788) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 9002758786880050085908) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 9297933718055750565916) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 882780300131205128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 1062964968028889170) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457353) (lf 891813885987192868) (lf 3457353) (lf 3457353)))) (node (node (node (lf 107762072748165) (lf 10939662360) (lf 7674728333653995716650) (lf 107762072748165)) (node (lf 24741897609229) (lf 819749693805674540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 1693423836756623416) (lf 972885280778911752) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1140973577) (lf 819734300642885648) (lf 972888582803505212) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 1135020364117164078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1004410480452206634) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 891816085010481164) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 12482723864) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 9150512907644345892928) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 1062957277017636932) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 972880883537641492) (lf 3359007) (lf 3359007))) (node (node (lf 6509830169) (lf 9150404801462079504412) (lf 6509830169) (lf 6509830169)) (node (lf 180325276221448) (lf 1004423672310235144) (lf 180325276221448) (lf 180325276221448)) (node (lf 7449731119) (lf 1098999263142862940) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 1098981670956531748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 972886383109128242) (lf 7305658333200028598407)) (node (lf 129754989961386) (lf 136350985551916) (lf 129754989961386) (lf 129754989961386)) (node (lf 14832836819) (lf 105015306240036) (lf 14832836819) (lf 14832836819)) (node (lf 16980599027) (lf 1098997065461956616) (lf 16980599027) (lf 16980599027))) (node (node (lf 1543675923) (lf 7896071233846752313360) (lf 990910678431400004) (lf 1543675923)) (node (lf 66524816023593) (lf 138550948364346) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810651) (lf 1004418177570586674) (lf 1810651) (lf 1810651)) (node (lf 2023615) (lf 990902974870536204) (lf 2023615) (lf 2023615))) (node (node (lf 51129237069845) (lf 927847081589604376) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362575929) (lf 9298140911126400680014) (lf 4362575929) (lf 4362575929)) (node (lf 16577781959) (lf 1098987168514957382) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 9002947938064399990804) (lf 3195179) (lf 3195179))) (node (node (lf 10773348921001831055364) (lf 1116978477548699676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027415749) (lf 122606955347980) (lf 14027415749) (lf 14027415749)) (node (lf 16577896691) (lf 666607514057605128) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 945870276460675108) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 7305739406784581795878) (lf 1106053)) (node (lf 3825541159) (lf 102265856147496) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 14967046156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 1062924286098178056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 119857707090010) (lf 7748524324844804292664) (lf 11476787339)) (node (lf 3020234769) (lf 981879283209945132) (lf 3020234769) (lf 3020234769)) (node (lf 1098999269854691524) (lf 14967046180) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 68726792364093) (lf 14495809548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243006692703223812) (lf 1134992876326060056) (lf 8117504252211544850506) (lf 1243006692703223812)) (node (lf 103916399648939) (lf 16643981408) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 1062954527768805432) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 828743699055018004) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 92369446043676) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 666607518017028104) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 118761215221840) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 828760191729549348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 972892979373686822) (lf 1409359877)) (node (lf 129205167038635) (lf 9150449844055423057960) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965263) (lf 1004403881905946644) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 972878683709046792) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 92368640737296) (lf 8707809059874974351416) (lf 5301739535)) (node (lf 133603213631667) (lf 16643981358) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 1004417077253636134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 1098976173398310924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963870385950048390) (lf 963864884028997656) (lf 8707854109065387671632) (lf 963870385950048390)) (node (lf 35738221912093) (lf 1116992771199991862) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 9002776801278559600660) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 85769423536156) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 909832137216704520) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 1099000918718709842) (lf 16980484331) (lf 16980484331)) (node (lf 3293515) (lf 118759604289572) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764852231) (lf 864783498371137576) (lf 7674755355251759988778) (lf 4764852231)) (node (lf 4094009381) (lf 94564442816556) (lf 4094009381) (lf 4094009381)) (node (lf 12470404365078690807826) (lf 122610043224084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130745) (lf 7674755336560062316552) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957261) (lf 79172353769488) (lf 990910677894529084) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 138546787385390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 122610043404330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 936856480001851404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 14630469656) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 963875880890449984) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2007269) (lf 1098986069003329604) (lf 2007269) (lf 2007269)) (node (lf 3522847) (lf 7674737328758622568468) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 7896071240443822080028) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 1098983321566609416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211053) (lf 666607512983797768) (lf 7584211053) (lf 7584211053)) (node (lf 3391835) (lf 1098986069003108388) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2751602697) (lf 14362632278) (lf 990910677223440434) (lf 2751602697)) (node (lf 15839232173) (lf 819749696624312364) (lf 15839232173) (lf 15839232173)) (node (lf 14832787653) (lf 105015977410596) (lf 14832787653) (lf 14832787653)) (node (lf 16846315739) (lf 909808493555515404) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 8043708236831480463376) (lf 9003074065242245660740) (lf 5570256915)) (node (lf 11511308769138242404392) (lf 12885688384) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14832853149) (lf 1062972119552196658) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 118761215098892) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 105560632983576) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 9298140915524447191126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711983273) (lf 945866978798223434) (lf 16711983273) (lf 16711983273)) (node (lf 3244337) (lf 9003001981259928535060) (lf 3244337) (lf 3244337))) (node (node (lf 30239724199943) (lf 774711497971826728) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463941) (lf 107764957872140) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 7453151213295266594824) (lf 16577880275) (lf 16577880275)) (node (lf 3228003) (lf 1098992666072973348) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 972878685722312742) (lf 1597573)) (node (lf 2751766537) (lf 119858042454056) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967755) (lf 129757338238988) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863588) (lf 972868788104249352) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 909820593553129611) (lf 79167924404240) (lf 9002902921859335503928) (lf 909820593553129611)) (node (lf 7583670289) (lf 1135001672419639340) (lf 7583670289) (lf 7583670289)) (node (lf 1098999269451923604) (lf 129757338239012) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139105067245757) (lf 828753594659684364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 819747494782369816) (lf 8707809069770579001418) (lf 85771907383428)) (node (lf 138001394393243) (lf 138555109113976) (lf 138001394393243) (lf 138001394393243)) (node (lf 827459) (lf 882810542942093372) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 945837291111481364) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 8043537106642709839900) (lf 778255) (lf 778255)) (node (lf 1876165) (lf 122604673597448) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1062963868517261392) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 909824986230177828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 9663963152) (lf 1098997067475222566) (lf 2483134469)) (node (lf 1053936882281627786) (lf 927833889731887144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434513) (lf 1004410478975811604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 7305757404690416893960) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 94567664025616) (lf 8707854095871248138296) (lf 5301985295)) (node (lf 1089973376620322978) (lf 100062001020974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711885015) (lf 1004423674323501094) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 909828284765110284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 1135001672419213336) (lf 8707854110164899299410) (lf 31337759285257)) (node (lf 106115557187757) (lf 927843784262795322) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 1004417079266902084) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 7305739396888977145876) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 119857237147676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 945860934235734024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 129756869156972) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 882808885621522468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 8117504234619358806058) (lf 10134560903)) (node (lf 7315365933) (lf 100067101294636) (lf 7315365933) (lf 7315365933)) (node (lf 16309215443) (lf 1062930883168428052) (lf 16309215443) (lf 16309215443)) (node (lf 136905641107641) (lf 7748569334452799012872) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114909770817673) (lf 105562780467216) (lf 7453376426261984362564) (lf 114909770817673)) (node (lf 1515577) (lf 12214599734) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1099000916034355242) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 936857579513495564) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 16912449560) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 105560633245760) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 118760544919622) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 972888580119150612) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 8043708243428550230044) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 81370235961356) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 882780298318807048) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 1062958370958917668) (lf 3277149) (lf 3277149)))) (node (node (node (lf 92918464454789) (lf 917571) (lf 7231970454783723536440) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 7600923344060025405484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14161584277) (lf 108864469516324) (lf 14161584277) (lf 14161584277)) (node (lf 16846119099) (lf 1062930883167813644) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 963849492611383312) (lf 972891882009526342) (lf 10403094675)) (node (lf 136902151184567) (lf 117661569302606) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1004410481391730744) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 118761349333004) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736230924) (lf 1135020364117164056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 1117012562409160794) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136354878750888) (lf 118760812568650) (lf 136354878750888) (lf 136354878750888)) (node (lf 3309875) (lf 936839987327189028) (lf 3309875) (lf 3309875))) (node (node (lf 88859811120682653817520134) (lf 7600833269868454576168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611409) (lf 108858027065356) (lf 15906611409) (lf 15906611409)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643)) (node (lf 3457387) (lf 1098993765584617508) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1098999263142838308) (lf 155653)) (node (lf 1035920284480454790) (lf 11274666024) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129757137731786) (lf 115454224359436) (lf 129757137731786) (lf 129757137731786)) (node (lf 1675407239156768882) (lf 846751500763168776) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 92368641532036) (lf 105564055928896) (lf 7674728341350577111096) (lf 92368641532036)) (node (lf 4362461225) (lf 9298023798844391161900) (lf 4362461225) (lf 4362461225)) (node (lf 16443449541) (lf 114355585286180) (lf 16443449541) (lf 16443449541)) (node (lf 68727732019293) (lf 101158828146700) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013756563) (lf 10469212184) (lf 9002956972751445442630) (lf 12013756563)) (node (lf 136351858475176) (lf 14362083414) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 1004413779926663224) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 129756868476940) (lf 8657838145) (lf 8657838145))) (node (node (lf 846764701413228692) (lf 1135026961187029016) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 1135043453861691488) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 801734195516096548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3506553) (lf 972886382303821862) (lf 1204363)) (node (lf 11342766217) (lf 7084369471799921393704) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297862) (lf 81370236092436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896983) (lf 972870987127537672) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887652990688889487364) (lf 79172353589264) (lf 9002920936257845018680) (lf 9887652990688889487364)) (node (lf 11215908652483279650832) (lf 12482723886) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12618104422856248672278) (lf 860288695038050342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719037) (lf 1098969576328445964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 92366493253656) (lf 972892982192259152) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 864791191529979958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 118760075132988) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7674593213570546450452) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 8043555121041219354652) (lf 1564833) (lf 1564833)) (node (lf 6912925767) (lf 860288693024784392) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930667) (lf 122610043732050) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 1098976173398310948) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 1597464) (lf 9002839863767970807850) (lf 10000343173)) (node (lf 4094009387) (lf 92366493712424) (lf 4094009387) (lf 4094009387)) (node (lf 12396716473473078771728) (lf 936830091722743828) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1693423836756623476) (lf 8707709954294892953608) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892706439) (lf 9150359758868735950864) (lf 972885284268572732) (lf 13892706439)) (node (lf 31339772796967) (lf 1116998268757737518) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004403883382341674) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056831) (lf 1062950674377408524) (lf 1056831) (lf 1056831))) (node (node (lf 10330428900450345598984) (lf 6442827800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 8043708263219759530048) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 122610043617348) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8707691946493453205524) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 7084369465202851627036) (lf 6509830173) (lf 6509830173)) (node (lf 180325276237892) (lf 122610043125768) (lf 180325276237892) (lf 180325276237892)) (node (lf 7584211023) (lf 134155385634932) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 118759872757796) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 1335342) (lf 9002839868166017318962) (lf 11208417415)) (node (lf 59927477723149) (lf 119858310889516) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 105014500835364) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 972892977360420872) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155233928) (lf 138548129792016) (lf 972891881875308612) (lf 936836693155233928)) (node (lf 66524279136297) (lf 12483035194) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567305453124927516) (lf 1004411580500721714) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056383) (lf 1098987168514752524) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 100063074762776) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 963883576398102606) (lf 1564859) (lf 1564859)) (node (lf 1892519) (lf 1062958370959122502) (lf 1892519) (lf 1892519)) (node (lf 3227943) (lf 972891878654083092) (lf 3227943) (lf 3227943))) (node (node (lf 10773096719422698307588) (lf 981870488190664732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 91265840758796) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 990866690986311688) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 990902974870536228) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 9002812839971183280166) (lf 155659)) (node (lf 2751782949) (lf 92366493302824) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 14496030732) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 945830694041714696) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 117660831187030) (lf 9002893914660080746552) (lf 5033271307)) (node (lf 7583834159) (lf 963864884700430380) (lf 7583834159) (lf 7583834159)) (node (lf 14832672917) (lf 122609640030244) (lf 14832672917) (lf 14832672917)) (node (lf 68727329366109) (lf 111055640756236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 85768349646872) (lf 9003002008747719229510) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 14630649946) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 118760075100216) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304157634752) (lf 1099008059235991564) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 990895282853224596) (lf 138546787516440) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 680003) (lf 74773166129160) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 1004418179583852624) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 936842186350477348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 972891879862042662) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7600923341861002149928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 6936804508817045258248) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 702640713149677584) (lf 8707800052675719594040) (lf 1171471)) (node (lf 11289920815357227327522) (lf 14630469678) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748119) (lf 1004410480183771174) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527069) (lf 118758664650764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 819749693805658136) (lf 990910679236706384) (lf 12282159239)) (node (lf 68723839311931) (lf 981884780768084022) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 10469359644) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1004410478170505224) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 1062972121699680338) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162443) (lf 909828284765110308) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 89620667564060) (lf 972885283060613162) (lf 1105927)) (node (lf 59926403964965) (lf 864785690750468140) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 1004418175557320724) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693423836756607032) (lf 8117450172732132589576) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1140957193) (lf 864770297587679248) (lf 972891881338437692) (lf 1140957193)) (node (lf 135802102669491) (lf 117655261069358) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 909832139498405930) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 936852081955274764) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 12885426200) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 9298086860234290741312) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 1062957271447494724) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 8707709960891962720276) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 837755299040804892) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1062954524547579912) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 936856480001851428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 12214362166) (lf 9002902918560800620594) (lf 1122313)) (node (lf 15839109290) (lf 138550008840236) (lf 15839109290) (lf 15839109290)) (node (lf 14564352197) (lf 122607492284452) (lf 14564352197) (lf 14564352197)) (node (lf 16980599019) (lf 9003001974662858768392) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 864770299735310352) (lf 1062968272469459012) (lf 3422724115)) (node (lf 66524816023577) (lf 113262583201856) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353243) (lf 118760075051058) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 1062960569982205964) (lf 1958111) (lf 1958111))) (node (node (lf 51129237069837) (lf 963875879145439256) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575905) (lf 113257214640206) (lf 4362575905) (lf 4362575905)) (node (lf 16577781927) (lf 1099000917913403462) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 990910675210174484) (lf 3260715) (lf 3260715))) (node (node (lf 10773348923200854310916) (lf 1134992876326617116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832771275) (lf 105015708942348) (lf 14832771275) (lf 14832771275)) (node (lf 16846332147) (lf 6272559592575707807752) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 118761215098916) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 7453313359374526644262) (lf 1138821)) (node (lf 2751782921) (lf 105564391079976) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 120952655151116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582645) (lf 1098953083654012936) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 10939662432) (lf 972886383511781432) (lf 11476885643)) (node (lf 7583670313) (lf 9298140892434703007788) (lf 7583670313) (lf 7583670313)) (node (lf 990910679371776148) (lf 120952655151140) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 114852675792889672658288700) (lf 120952453365772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243008891726479364) (lf 774711497837576216) (lf 9002947967751213940810) (lf 1243008891726479364)) (node (lf 138001394393267) (lf 16912449632) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1062972119954849848) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 891794094777729044) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 7084306414808068325404) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 122610043715664) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 846774590507466788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8117513239619590307878) (lf 2483101701)) (node (lf 129204227498123) (lf 9298023796645367906344) (lf 129204227498123) (lf 129204227498123)) (node (lf 5436465169) (lf 846758100181942292) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 8117396129536604045320) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 756683908678221840) (lf 990910677626093624) (lf 3154239499)) (node (lf 133602945163411) (lf 16912449582) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 1004418176765280294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 846777889042399244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301653) (lf 94564442800152) (lf 9003002014245277368400) (lf 31337759301653)) (node (lf 68723839311917) (lf 1135007169977909302) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3391763) (lf 9002812830075578630164) (lf 3391763) (lf 3391763))) (node (node (lf 1826967) (lf 100066027552796) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 1004413776705437704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127639725) (lf 120960776134748) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342667) (lf 990893079265738788) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764917767) (lf 92369916395560) (lf 972888581595545642) (lf 4764917767)) (node (lf 3020201997) (lf 94565516558380) (lf 3020201997) (lf 3020201997)) (node (lf 12470512451469747699730) (lf 990873288258060308) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249018101) (lf 972888579313844232) (lf 17249018101) (lf 17249018101))) (node (node (lf 5435957257) (lf 1116971880478523408) (lf 1062968271932588092) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 102266795671606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 990885382885965866) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 118760409694220) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 786456) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 9298122889031309770816) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876165) (lf 1099000917779185732) (lf 1876165) (lf 1876165)) (node (lf 3178789) (lf 8117459186528457113620) (lf 3178789) (lf 3178789))) (node (node (lf 12953329809) (lf 864776896805077020) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 1098953083654496264) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 74769206706184) (lf 8657969261) (lf 8657969261)) (node (lf 3490139) (lf 936857579513495588) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751668233) (lf 1335392) (lf 1098997068280528946) (lf 2751668233)) (node (lf 3154468903) (lf 819749697698054188) (lf 3154468903) (lf 3154468903)) (node (lf 16443482323) (lf 107764957872164) (lf 16443482323) (lf 16443482323)) (node (lf 16846315707) (lf 936830091722391564) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 927820694518611984) (lf 972888583474593862) (lf 5570453523)) (node (lf 11511308765289750265880) (lf 12885819456) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2072797) (lf 1099000916571226162) (lf 2072797) (lf 2072797)) (node (lf 8658067577) (lf 990906273405468684) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 1116998268757737496) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557171361) (lf 117655261151318) (lf 106115557171361) (lf 106115557171361)) (node (lf 16644882660) (lf 1004418179181199434) (lf 16644882660) (lf 16644882660)) (node (lf 3162419) (lf 9003074038853966594068) (lf 3162419) (lf 3162419))) (node (node (lf 88858040197222780681601030) (lf 94569274638376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906611403) (lf 107758515421196) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 7674512142180183867400) (lf 16577880243) (lf 16577880243)) (node (lf 3260771) (lf 118761349333028) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 8117396146029278461990) (lf 1138823)) (node (lf 31338833158153) (lf 11275075624) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 134153237331980) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 9663873040) (lf 7674755362948341383224) (lf 15944059559947)) (node (lf 4362412049) (lf 1116987273641852972) (lf 4362412049) (lf 4362412049)) (node (lf 1098999269854576788) (lf 134148203995172) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139105067180253) (lf 945847186716147724) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 864783491727163416) (lf 990910678834053194) (lf 1237015)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 882808887433527356) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 118757188206612) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 756690506821730332) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 765686709819359240) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 1098992666073096272) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 936846584397053988) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 10939924496) (lf 9003001991155533185062) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 9298086847040151207976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 891817739512496148) (lf 7584096337) (lf 7584096337)) (node (lf 9150697582724241866934) (lf 7453331357280361742344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 6715389541134645952528) (lf 9003002001051137835064) (lf 9731956875)) (node (lf 1089971177395601554) (lf 927847081589604398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644776150) (lf 1062972118746890278) (lf 16644776150) (lf 16644776150)) (node (lf 9335178535360133824700) (lf 936849882931986444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338296188937) (lf 376856) (lf 1062970472834891868) (lf 31338296188937)) (node (lf 106115557187741) (lf 981886979791339578) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 945863680263340100) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7453313349478921994260) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 10469769244) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 945830694914506760) (lf 5436399685) (lf 5436399685)) (node (lf 15906676909) (lf 129756868477023) (lf 15906676909) (lf 15906676909)) (node (lf 3490127) (lf 891816085010481188) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 864785690951942188) (lf 8707800044979138199594) (lf 11208302727)) (node (lf 7315234829) (lf 102266124582956) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 1062972117538930708) (lf 14430134419) (lf 14430134419)) (node (lf 17249018073) (lf 972891877848776712) (lf 17249018073) (lf 17249018073))) (node (node (lf 87970662170760) (lf 119856431841296) (lf 7674737355146901635140) (lf 87970662170760)) (node (lf 35737953558569) (lf 12214730806) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 1004403883919212594) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 945864778902454284) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 864791188308672536) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1116998268757999680) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 118760544133190) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8117477200926966628372) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 927827291588378652) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 122605478772748) (lf 15772278987) (lf 15772278987)) (node (lf 7986913395) (lf 909801896485683208) (lf 7986913395) (lf 7986913395)) (node (lf 3293533) (lf 1098987168514752548) (lf 3293533) (lf 3293533)))) (node (node (node (lf 79174032212100) (lf 1597552) (lf 972880885953560632) (lf 79174032212100)) (node (lf 3154485289) (lf 7896071249239915102252) (lf 3154485289) (lf 3154485289)) (node (lf 16443400341) (lf 108858027065380) (lf 16443400341) (lf 16443400341)) (node (lf 9298289549712696230074) (lf 1098959680723648524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 981863890047156240) (lf 8117504250012521594950) (lf 12013707411)) (node (lf 136901614297257) (lf 119860592590926) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 891817741928415288) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 990907372917112844) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 117655261069336) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 1135026961187078234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16644882600) (lf 122610043666506) (lf 16644882600) (lf 16644882600)) (node (lf 3326259) (lf 945847186716147748) (lf 3326259) (lf 3326259))) (node (node (lf 100616656707719) (lf 7895981175048344272936) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611397) (lf 111057050353676) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 747672307484622856) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178861) (lf 120960775323684) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 1099008059235991588) (lf 286725)) (node (lf 8486322021408760414342) (lf 864783491727212584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682628) (lf 115461539381260) (lf 129757137682628) (lf 129757137682628)) (node (lf 1675405039932162148) (lf 882780298319003656) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1138699) (lf 113260637192270) (lf 972885284000137272) (lf 1138699)) (node (lf 3154452497) (lf 927836087681400876) (lf 3154452497) (lf 3154452497)) (node (lf 14564237461) (lf 122609505796132) (lf 14564237461) (lf 14564237461)) (node (lf 70926889558109) (lf 103358119837708) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161240211) (lf 819740897712504856) (lf 990910678565617734) (lf 14161240211)) (node (lf 136352328261800) (lf 14362214486) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 936849883938816056) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 134154915053580) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084564) (lf 7516979224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 12818571276) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1098989367538212938) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 828755793682972708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3187075) (lf 972888581327110182) (lf 1335435)) (node (lf 12416524425) (lf 7600878305864728363048) (lf 12416524425) (lf 12416524425)) (node (lf 8191291231262545068174) (lf 122605478903828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 8117333079141820743688) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997286160605194) (lf 1116971880478343184) (lf 7748569360841078079544) (lf 9887652997286160605194)) (node (lf 11216124835160998084624) (lf 12885426222) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12618104422856248573974) (lf 1004403883113906214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653533) (lf 828755793682972684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 1116985074618007576) (lf 8117513262709334491216) (lf 5838921751)) (node (lf 1548349) (lf 9150449851752004452406) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 990895278490615868) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 8117315071340380995604) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 774704904257503260) (lf 1826977) (lf 1826977)) (node (lf 5839052807) (lf 1004403881100640264) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930661) (lf 990907373118521426) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375433) (lf 846777889042399268) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221568645) (lf 105564055535640) (lf 972880885014036522) (lf 13221568645)) (node (lf 3020251149) (lf 1134999473396514856) (lf 3020251149) (lf 3020251149)) (node (lf 14027448465) (lf 936830092729516052) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259515448) (lf 9002857859474782650376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 7674737350748855124028) (lf 1187857)) (node (lf 31339772698647) (lf 981897974504865838) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 882810541734133802) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 1098979471933243404) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 7516569624) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115557073053) (lf 927847082797678656) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693637) (lf 990899676537126980) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 819740900531290140) (lf 2214797329) (lf 2214797329)) (node (lf 180324605132808) (lf 990896930509520904) (lf 180324605132808) (lf 180324605132808)) (node (lf 7584210991) (lf 1062970465587028060) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 990895278289027108) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 548910) (lf 972885283597484082) (lf 13355901063)) (node (lf 130304812884139) (lf 11543511084) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605361344659) (lf 122606686879780) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 990910674404868104) (lf 8389615675) (lf 8389615675))) (node (node (lf 114359947894920) (lf 7084369458605781860368) (lf 8707800059272789360708) (lf 114359947894920)) (node (lf 66524279136281) (lf 12483166266) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861148) (lf 936846585403932722) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 945866977925742604) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1116992771199516696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 9298122896727891165262) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1062972120894373958) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 8117504222524730900500) (lf 3326247) (lf 3326247))) (node (node (lf 10773348923201055662114) (lf 9150566931048665137180) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129206509461643) (lf 105014769303564) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 1062924286097981448) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 1062960569982205988) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 6936804525309719674918) (lf 286739)) (node (lf 31338833174565) (lf 1134999473395974184) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 14497079308) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114419) (lf 118756382900232) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033287691) (lf 119857706958938) (lf 7453376419664914595896) (lf 5033287691)) (node (lf 7583686673) (lf 963864885774172204) (lf 7583686673) (lf 7583686673)) (node (lf 16443482261) (lf 14497079332) (lf 16443482261) (lf 16443482261)) (node (lf 68727329366077) (lf 114354578292748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496403) (lf 85769423388696) (lf 7748569370736682729546) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 122610043519032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 747678904554389524) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 6346436651858344083484) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 122604673400840) (lf 1614019) (lf 1614019)) (node (lf 109412288176133265261412394) (lf 118761215098943) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408193) (lf 118758664650788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3539325) (lf 8117504232420335550502) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 864783493874843688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1004400583371014164) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 7231952413996934955016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 6346436645261274316816) (lf 9002947957855609290808) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 786478) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 1004411579695415334) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 1062942977795899404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 864785690750451736) (lf 1062968273274765392) (lf 14429642887)) (node (lf 33539064438813) (lf 100063075106870) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7674611227969055965204) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 864776894657445916) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 891817738707189768) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 1098993770618060882) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244363) (lf 936849882931986468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 92369915854888) (lf 7453376411968333201450) (lf 2617319431)) (node (lf 33538124898317) (lf 927836086473179180) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026183699) (lf 118760074805268) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130805) (lf 9002893888271801679880) (lf 16712130805) (lf 16712130805))) (node (node (lf 44531361882121) (lf 963849490866225168) (lf 8117504244514963456060) (lf 44531361882121)) (node (lf 135801968418983) (lf 119853210615854) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 1004418177033715754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 118759872757772) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 13825064984) (lf 6107389979) (lf 6107389979)) (node (lf 864795044787617948) (lf 8043744292016778559552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6778560549) (lf 1062972120760156228) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 7674728321559367811092) (lf 3440927) (lf 3440927))) (node (node (lf 6510092321) (lf 837755300114546716) (lf 6510092321) (lf 6510092321)) (node (lf 58829979607051) (lf 1062924286098661384) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911055) (lf 1099008059235991647) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 118760409694244) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541666230281) (lf 13087801408) (lf 9002920932959310135346) (lf 22541666230281)) (node (lf 129754989961386) (lf 7084369473998944649260) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443449555) (lf 105015708942372) (lf 16443449555) (lf 16443449555)) (node (lf 16980599003) (lf 81366276538380) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 864770300809052176) (lf 1098997069488488516) (lf 5570207763)) (node (lf 66524279021593) (lf 117660629778496) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853149) (lf 122610043469874) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 1098989367538040844) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 981890277923356696) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543137) (lf 1135020364117311566) (lf 4362543137) (lf 4362543137)) (node (lf 15503777959) (lf 936859779543466058) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1062968269248233492) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 1134992876326748188) (lf 1368103) (lf 1368103)) (node (lf 15906513099) (lf 101161445556236) (lf 15906513099) (lf 15906513099)) (node (lf 16443662547) (lf 6789068426640514777096) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 990906273405468708) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 7674674288259443916838) (lf 1204357)) (node (lf 31338833174537) (lf 113260972589096) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 122610311200780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114405) (lf 6789149491433807593480) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624369291) (lf 702640708586242064) (lf 8117459206319666413624) (lf 13624369291)) (node (lf 4362444817) (lf 94565516967980) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269854691476) (lf 122610311200804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 114852675792889672121417788) (lf 129749620129804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 92362064068632) (lf 972892981789605962) (lf 10537312403)) (node (lf 103916399583387) (lf 16643981424) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1098983324787834936) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 909808493555646484) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 7600815248872875294748) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 105012487553032) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 990906273606893648) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 882803388063301668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 990910676418134054) (lf 4630585349)) (node (lf 837764100167843978) (lf 8043708250025619996712) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 882810540257738772) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 756683909751963664) (lf 1062968271664152632) (lf 5301723147)) (node (lf 133603213598867) (lf 864791188308672558) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 118760074952742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 882806686598234124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301641) (lf 94565516541976) (lf 9003074071839315427408) (lf 31337759301641)) (node (lf 68723839311901) (lf 864793389479493690) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 936856487451033668) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 102265050841116) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 936853734980976648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 120960775348316) (lf 15906726061) (lf 15906726061)) (node (lf 3359055) (lf 1062950674377408548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 9002920928561263624234) (lf 4765048839)) (node (lf 7315234853) (lf 1116987273641312300) (lf 7315234853) (lf 7315234853)) (node (lf 12470512453668770955282) (lf 1004423673115541524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114393) (lf 8117477194329896861704) (lf 16712114393) (lf 16712114393))) (node (node (lf 82209907356971112272592904) (lf 100065222246416) (lf 1098997068951617596) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 990899676335603724) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 917528) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898615964) (lf 981890278326222912) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443613413) (lf 936857586962661446) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 8707754996888236507156) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 864776897878818844) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 1099000913752653832) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194641) (lf 828737101985054728) (lf 7584194641) (lf 7584194641)) (node (lf 3178845) (lf 118760543928356) (lf 3178845) (lf 3178845)))) (node (node (node (lf 79790579942186610048679940) (lf 917539) (lf 9003001997752602951730) (lf 79790579942186610048679940)) (node (lf 3154436111) (lf 9150404810258172526636) (lf 3154436111) (lf 3154436111)) (node (lf 14832787605) (lf 107758515421220) (lf 14832787605) (lf 14832787605)) (node (lf 16846250203) (lf 118757188075532) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 927820695592353808) (lf 8117477228414757322822) (lf 82814444134824463330082835)) (node (lf 94300641436780481776779288) (lf 136352327729216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810589) (lf 882810542673657912) (lf 1810589) (lf 1810589)) (node (lf 8658067553) (lf 1062963868517138444) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 113256140750872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197728441) (lf 1135024762163822678) (lf 141300197728441) (lf 141300197728441)) (node (lf 136354878750888) (lf 118760812396607) (lf 136354878750888) (lf 136354878750888)) (node (lf 3195187) (lf 828753594659684388) (lf 3195187) (lf 3195187))) (node (node (lf 88859811120685952419553314) (lf 6715389554328785485864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771269) (lf 122608700391436) (lf 14832771269) (lf 14832771269)) (node (lf 16846315731) (lf 7748299118475156291592) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 990907372917112868) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8707691956389057855526) (lf 1204359)) (node (lf 3825541129) (lf 11275206696) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 134148203995148) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 7453250292487068925960) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 819734300642705424) (lf 972888582535069752) (lf 24740957921293)) (node (lf 7583834153) (lf 1135001672419770412) (lf 7583834153) (lf 7583834153)) (node (lf 1761367) (lf 134155384815652) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 118758396182540) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677910035) (lf 927833887449874456) (lf 1062968272872112202) (lf 1677910035)) (node (lf 9224227824150620029098) (lf 7600923349557583544374) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 909830485197799484) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 990873288056274964) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 774704900902060060) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1004396184519131144) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1099000918584492112) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 945853783786012708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 9664225296) (lf 7231952432688632627242) (lf 2483200005)) (node (lf 1053944578863022218) (lf 8043744278822639026216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223377) (lf 1004411578487455764) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 7674692286165279014920) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 7084324422609508073488) (lf 9003074058645175894072) (lf 9731956871)) (node (lf 1089973376418857106) (lf 963875879145439278) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 1098983323579875366) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 945857082320945164) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330320810210796666888) (lf 105557411610648) (lf 1099008065946943596) (lf 10330320810210796666888)) (node (lf 139101174472891) (lf 102262098362426) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 7674674278363839266836) (lf 3326229) (lf 3326229))) (node (node (lf 2214830105) (lf 10469900316) (lf 2214830105) (lf 2214830105)) (node (lf 4765294601) (lf 1004418174752014344) (lf 4765294601) (lf 4765294601)) (node (lf 16980484269) (lf 129757339123820) (lf 16980484269) (lf 16980484269)) (node (lf 3260753) (lf 909830483788398628) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355786375) (lf 94568939520044) (lf 990910676686569514) (lf 13355786375)) (node (lf 33538124849165) (lf 105564659515436) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309248211) (lf 1098983322371915796) (lf 16309248211) (lf 16309248211)) (node (lf 17249018041) (lf 8117504215927661133832) (lf 17249018041) (lf 17249018041))) (node (node (lf 936836693155233928) (lf 9664462864) (lf 972886384317087812) (lf 936836693155233928)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 882810542271004722) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 118760543928332) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 927841584031383576) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1135012667535917120) (lf 516151) (lf 516151)) (node (lf 1958119) (lf 122610043633734) (lf 1958119) (lf 1958119)) (node (lf 3326245) (lf 8707773011286746021908) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 9298086840443081441308) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 12818087948) (lf 13893197963) (lf 13893197963)) (node (lf 8255348851) (lf 936823494652559368) (lf 8255348851) (lf 8255348851)) (node (lf 3342685) (lf 936859778536783908) (lf 3342685) (lf 3342685)))) (node (node (node (lf 756683911430455428) (lf 100066497658934) (lf 8117414170323392626744) (lf 756683911430455428)) (node (lf 4362461229) (lf 864785692898099244) (lf 4362461229) (lf 4362461229)) (node (lf 14832836805) (lf 122608834625572) (lf 14832836805) (lf 14832836805)) (node (lf 2072701) (lf 91262015537164) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 79172354179088) (lf 8707800060372300988486) (lf 14161191059)) (node (lf 136902151184553) (lf 13825212494) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1062964968028782604) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 1135024762163740696) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 1135026961187209306) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16644866216) (lf 990902975072010314) (lf 16644866216) (lf 16644866216)) (node (lf 3359031) (lf 118758396182564) (lf 3359031) (lf 3359031))) (node (node (lf 127005875314855) (lf 774711501327269928) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472298791108) (lf 122609103093772) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2007157) (lf 765686706262540296) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 129756868476964) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 6789167522324991524902) (lf 90119)) (node (lf 1035927981061849222) (lf 927833887449923624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129757137731780) (lf 115455096930316) (lf 129757137731780) (lf 129757137731780)) (node (lf 1675407238955417700) (lf 909801896485879816) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1006739467) (lf 113262784675918) (lf 8117450199120411656248) (lf 1006739467)) (node (lf 7583686697) (lf 927836088755142700) (lf 7583686697) (lf 7583686697)) (node (lf 16443449493) (lf 115461539381284) (lf 16443449493) (lf 16443449493)) (node (lf 70926889492573) (lf 107756703219724) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161436819) (lf 864776894657298456) (lf 1062968272603676742) (lf 14161436819)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004417078461595704) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 1062970465587003404) (lf 17249050817) (lf 17249050817))) (node (node (lf 990895282853224602) (lf 138546787385368) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 122610311200831) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 1099000918181838922) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 846770192460890148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8117477210822571278374) (lf 1335443)) (node (lf 101166412513416) (lf 819747497601056808) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 860278798225293332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 972875385174114312) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652997285959254020) (lf 6346382602065745772560) (lf 972891881070002232) (lf 9887652997285959254020)) (node (lf 1466419) (lf 13825065006) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 882810541465698342) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 846770192460890124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159251) (lf 94561087356952) (lf 8707809073069113884752) (lf 12282159251)) (node (lf 35738222026797) (lf 927841586313281590) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 1004423675799896124) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8707610881700160389140) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 774704905331245084) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 882810539452432392) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930605) (lf 1004423677276291154) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 882806686598234148) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 10939531288) (lf 7453367404769078444074) (lf 13221666949)) (node (lf 7315234859) (lf 11543101484) (lf 7315234859) (lf 7315234859)) (node (lf 14027440272) (lf 1004417076045676564) (lf 14027440272) (lf 14027440272)) (node (lf 1693419988264583224) (lf 7674728314962298044424) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1140973581) (lf 9664053264) (lf 972886383780216892) (lf 1140973581)) (node (lf 65424767508519) (lf 113257214492718) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139083) (lf 882798991828877354) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 882808885621522444) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 12214255640) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 927847083871420480) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 7674692292762348781588) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 819740901605031964) (lf 4362346521) (lf 4362346521)) (node (lf 180325276237832) (lf 990866691188293640) (lf 180325276237832) (lf 180325276237832)) (node (lf 7449927727) (lf 1062972122370768988) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 1062952873400696868) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 1597486) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 12617883818) (lf 11543642156) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 122606955348004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 1062968268442927112) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 9150404794865009737744) (lf 9002947964452679057476) (lf 1204243)) (node (lf 35737953443865) (lf 136351925076026) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846287716380) (lf 945860937054306354) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2023647) (lf 118760812396556) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025429) (lf 864793387331960856) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 981897974907617358) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1098987173548294214) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8707800032884510294036) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 85769423945756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 93464864047116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 1098953083653816328) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473761) (lf 1098989367538040868) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 100066832859176) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 14496292876) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 990866690986508296) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033517067) (lf 119859854442586) (lf 7674737348549831868472) (lf 5033517067)) (node (lf 4362444841) (lf 9150548925446248644652) (lf 4362444841) (lf 4362444841)) (node (lf 16443285653) (lf 14496292900) (lf 16443285653) (lf 16443285653)) (node (lf 68727329235005) (lf 115454224138252) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944596496389) (lf 1116978477548142616) (lf 972891882277961802) (lf 15944596496389)) (node (lf 94905178124557991190806554) (lf 917600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106390194929471084095471648) (lf 990893079467360312) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 801722100888141844) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 756690502392545308) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 860268901815189512) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 118761216008272) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 1062942977795899428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8707800042780114944038) (lf 872488965)) (node (lf 102815948431499) (lf 864783494948585512) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223439) (lf 860288693830090772) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 7674674271766769500168) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 756683905322778640) (lf 8117513249515194957880) (lf 3154255887)) (node (lf 102816619585683) (lf 917550) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 936839988334166054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 118759201587212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429905047) (lf 927836086473162776) (lf 1098997070293794896) (lf 14429905047)) (node (lf 68723570860061) (lf 1135007169977778230) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 909834889686761540) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 972870987932844052) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 85768349794332) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 1004411577682149384) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314358828) (lf 1098993765584724050) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260747) (lf 945857082320945188) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 972886382572257322) (lf 4764803079)) (node (lf 59926403964941) (lf 963864884029014060) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668972421186) (lf 118757188689940) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130777) (lf 972886380290555912) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214731789) (lf 79171280027664) (lf 9002947960054632546364) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 7516979246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 118760074985514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 1062952873400696844) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 14362001432) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730668) (lf 963875879816708160) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1941733) (lf 1098986074036666436) (lf 1941733) (lf 1941733)) (node (lf 3490079) (lf 9002893894868871446548) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 7600923335263932383260) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 1062972116733624328) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131407344877774) (lf 1099008066416705644) (lf 131407344877774) (lf 131407344877774)) (node (lf 3359067) (lf 1062957271447273508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 13825761358) (lf 9002947954557074407474) (lf 1677860873)) (node (lf 129754989961386) (lf 7896026213243641315372) (lf 129754989961386) (lf 129754989961386)) (node (lf 14564352149) (lf 122607894986788) (lf 14564352149) (lf 14564352149)) (node (lf 16980598971) (lf 828743699054886924) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570224147) (lf 9150449830861283524624) (lf 9003002007648207601732) (lf 5570224147)) (node (lf 11511056563710617518104) (lf 119859653066816) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353243) (lf 1004423675128807474) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 945870276460675084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 105559559241752) (lf 51129237020685) (lf 51129237020685)) (node (lf 8657575993) (lf 981902372954128470) (lf 8657575993) (lf 8657575993)) (node (lf 16711999657) (lf 1004417079669555274) (lf 16711999657) (lf 16711999657)) (node (lf 3359023) (lf 8707854076080038838292) (lf 3359023) (lf 3359023))) (node (node (lf 30239724216359) (lf 9298275991627431346204) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 122607894986764) (lf 14832722117) (lf 14832722117)) (node (lf 16443662515) (lf 6936642379230459625480) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 1062963868517138468) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3342709) (lf 7748461264554416341030) (lf 1335429)) (node (lf 3825541157) (lf 117659019165736) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 129749620613132) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549861) (lf 7674593206973476683784) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624500363) (lf 774698303697911824) (lf 8707755016679445807160) (lf 13624500363)) (node (lf 7583834157) (lf 1116987273641721900) (lf 7583834157) (lf 7583834157)) (node (lf 1098997070428668052) (lf 129749620613156) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139105067245805) (lf 134148203511820) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312389) (lf 11274616856) (lf 8117513259410799607882) (lf 10537312389)) (node (lf 138001394393259) (lf 16912449648) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1099000916973879352) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 936830091722522644) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 7895963154052764991516) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 74773166325768) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1004423677142073424) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 891810587452260388) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1062968270456193062) (lf 1409392645)) (node (lf 1053944578930204834) (lf 927833888658145320) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412305) (lf 882786897200971796) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 7231970428395444469768) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 774698303832293392) (lf 1098997068683182136) (lf 5301723143)) (node (lf 837769598262853778) (lf 927841584031383598) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 122610043371558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 891813885987192844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338296188949) (lf 1116987273641295896) (lf 1098997070428012626) (lf 31338296188949)) (node (lf 68723570745373) (lf 864793390553235514) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 936856481008582724) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 7231952420594004721684) (lf 3227925) (lf 3227925))) (node (node (lf 1826959) (lf 105563585773596) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 1004417075240370184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 122610312216668) (lf 16980484325) (lf 16980484325)) (node (lf 3440975) (lf 1098979471933243428) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9597689991) (lf 819749701120606252) (lf 972891880130478122) (lf 9597689991)) (node (lf 4094009357) (lf 1135001672419229740) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 1062930883168165908) (lf 14698602707) (lf 14698602707)) (node (lf 16712114361) (lf 9002920909869565952008) (lf 16712114361) (lf 16712114361))) (node (node (lf 114908697059465) (lf 102264245534736) (lf 8707854098070271393852) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 113261912113206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1062972119015325738) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1062957271447273484) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 16643981336) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1004418178912763974) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 7674755343157132083220) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 9150449837458353291292) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 105013292728332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242064) (lf 846751500762972168) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244381) (lf 990900775847247908) (lf 3244381) (lf 3244381)))) (node (node (node (lf 92918464454791) (lf 1335408) (lf 9003074055346641010738) (lf 92918464454791)) (node (lf 7449468967) (lf 9297978762848117375020) (lf 7449468967) (lf 7449468967)) (node (lf 16443400389) (lf 122608700391460) (lf 16443400389) (lf 16443400389)) (node (lf 16846250171) (lf 990873288056143884) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 963849491537641488) (lf 7748569368537659473990) (lf 10134659219)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 882806688410271800) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 1098992666072973324) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 113257214492696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728417) (lf 119854284406874) (lf 141300197728417) (lf 141300197728417)) (node (lf 15436906664) (lf 118760813355082) (lf 15436906664) (lf 15436906664)) (node (lf 3277107) (lf 846767993437601828) (lf 3277107) (lf 3277107))) (node (node (lf 88859811084653856798556166) (lf 7084324435803647606824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513093) (lf 108864469516300) (lf 15906513093) (lf 15906513093)) (node (lf 16846315699) (lf 8117233999950018412552) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 1062964968028782628) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 7674728331454972461094) (lf 1335431)) (node (lf 101716168335497) (lf 136350717116456) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 134155384815628) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 7674611221371986198536) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 864770297587499024) (lf 8117477220718175928376) (lf 80999653353768227677749252)) (node (lf 7583637521) (lf 9298276000423524368428) (lf 7583637521) (lf 7583637521)) (node (lf 65426781003847) (lf 860285396503117862) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067049149) (lf 990883183660941324) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677910023) (lf 963862685005709336) (lf 1098997069891141706) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 8043645207327418089526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 936852082962071612) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 1062930883167944724) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 94568469331996) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 860285394489851912) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 118761350226002) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 118759201587236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 7453313361573549899818) (lf 4630683653)) (node (lf 1417261) (lf 963862685677174824) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 909808494965243924) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393785) (lf 972880882732335112) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892722831) (lf 774698307187736592) (lf 7305793462074738245692) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 105559559241774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1098969576328912934) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 118759604289548) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 113254932529176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399599773) (lf 1135009369001033786) (lf 103916399599773) (lf 103916399599773)) (node (lf 8929278100447367282850) (lf 118760410701892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 972878684514353172) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 136349911810076) (lf 2214830097) (lf 2214830097)) (node (lf 5436399625) (lf 118760074706952) (lf 5436399625) (lf 5436399625)) (node (lf 1135037413930598572) (lf 134154915668084) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293521) (lf 936852081955274788) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208351879) (lf 94568939651116) (lf 1062968270724628522) (lf 11208351879)) (node (lf 59927477723173) (lf 113261241024556) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569875) (lf 1098959680724262932) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 8707800026287440527368) (lf 16711884985) (lf 16711884985))) (node (node (lf 114358941237384) (lf 9664593936) (lf 7674755369545411149892) (lf 114358941237384)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 882803389875388466) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 990900775847247884) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 981884780365135896) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1116998268758130752) (lf 516143) (lf 516143)) (node (lf 2023655) (lf 990900776048754758) (lf 2023655) (lf 2023655)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 9298122869240100470812) (lf 1400995) (lf 1400995)) (node (lf 15772377291) (lf 6375637004) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 945830694041518088) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 945866977925742628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368171745412) (lf 100066497790006) (lf 7305793459875714990136) (lf 92368171745412)) (node (lf 3154485265) (lf 864785693971841068) (lf 3154485265) (lf 3154485265)) (node (lf 16443482329) (lf 111057050353700) (lf 16443482329) (lf 16443482329)) (node (lf 68727732084845) (lf 93461307228172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 1116971880479064080) (lf 972892981521170502) (lf 12013723795)) (node (lf 105565532897448) (lf 13825343566) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 1098993765584617484) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 119853210615832) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 9298276025712291807322) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 990883183660941348) (lf 3506487) (lf 3506487))) (node (node (lf 819747502366670982) (lf 774711502401011752) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 120960239354052) (lf 114355585286156) (lf 120960239354052) (lf 120960239354052)) (node (lf 13724936103172250681444) (lf 801715503818375176) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260781) (lf 134154915053604) (lf 3260781) (lf 3260781)))))))
set_option maxRecDepth 524288 in
private def p29452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c323e0c8250f811b4641a86d08feb20cc36847f3906e1b423f8c82f0da1179e40785e68b1b1fe42c645218fe614823f7c7f10a411d463f785208e9f1fdc290474d8fea14820cdc74f03351d263a8819a8e671d340cd47178e92066a07ac73301e9003e38b800e8e271c4c00747118e22003a386c70d001d0c3e1ad830e86130d6c184430b86b60c2a186c35b0619130627e84c0894713fc25144a589fe129220ac5010829104e280841287a30e241e843d587120f521e7c389079d11561c584548a1b13ec286450989f61422285c4fb0a1548160e69204863b0d8c18e40838a06020a102c1dd040928a60ef8a28a3ef0d8c8fb4fcf8aa63f3a8e2c1cb238947662c591d8a37317e48dc5183870a460a8c7c547231d46060f09180a35b140c8d6442b8a0e10aa11ac1df046908e60ef8238846f077c11b44cd8a0613321f3c39107cd45460f09150884b141c21244238a0e108a214c50708510b461b282d085ab0d9416a42d786ca0b5a191c363064508060ee8200840f0774103423b83be08ea15bc1e1056d0aee0f082ba88cf0e4c23341ff83ba07fa1dbc38f076d12de28284b6896b141425a44b38a0a12ca167c365059d0b4e1b282d2a2a70d8c8a942bf83c20afa15cc1e105710af60f082bc847b077c11e43b9871e0ee21dac38f07690ec61c783b087670e3c1d944af8a0a12ba258c50509610dee1b0837a86fb0d841be437986c20de226ac50309a9134628184d0899f140c26744d38a06134a903c38f240d47ae0ef91eaa39707448e5517b8a0a45ea8d2c1e1234946361b2918ca43320ac4148692a42f154430c40ab89f60d6c0a491790156036a90ac13f24271f9439fc81f0e7d1d2e3a5819aa42314bc30c520fa4161812906c1530305482e3cd8814a4131cec40a520780ce15b41dc520589f61c0c2865203829205d2900c0bb037147fe2a78578a3fb070c3f681750e8f1e4c3a3431d8cde0c72288c4fb0a21288e3f2881d903e20724adc95b1446246c16f891894470bac1728a2292b70bb417182e912b537be6f791fd02e205cc6e851fd9bee05b46f151fb8ac615d26f7cdef1bae05bc72049658daa1b74359492592ca2492518c151030528a61c8859f0a7d0c7e1b1831e92cb259417382dd1451259651882e1164924964b2892505b625ca102c05b040947e62b585670ddd0ab60ed82aca3ef19bc18f47218fbe1c828fac04300fd47ce16a812b00fd47c61c78561076947be0ee856304010d0e0e7834309ee47b2190c363064147b60a98186a3d7167c04b823aa3d3073c07051e786c207441bc422d83b2022411651e59d7e04e473a51e38ece1c8a8f0c0d101a637528efd1df23c22b541758adca3c30b741728af4a3bf255c4a382df129547761b185eb0bde0c8a8edc03b23ad47660ec808f0459475e2a283968f371f7c3cd51d581da00f48be91d3a2ea044239dc7df0e7547461768604a3470e140b7918323461e7439ec78b0e79473e296852f0cf5473638386b8a3970d248e4c70706fd471e37b8370a38b13ec37f84410a1d470e0e9837ea38302248cd51638a86458a7e7c54f1f9d46fe8da87050ddd46f6328865d0ddd1dce047822a81cb20943b940df81ca068406f50f1817e03727e8cfd10a96151c8784fd19f9e150c7e851bba37643942a49134a377150c2a290e6a373041c23342b38056455415982d28edf20c43b751b78fc61d164158744a36b19ac334853ea367165c2e7420383ba080a1c0c3610e120be41c051b186c20e028d7c1d301c946b6338845d09a146ae3c887e98fd61fa28d4c50306c619e437751a78c261ada8d2c5f9020e0aea0c5c1d301b506260c4819d0315466629091990b59468e0758112904f1d5438ec8270e391c662a990850a9e42d438c8ebea3431ff43ab519f82c604628cec68b0b59466e01780cd014546663fd88250fdd465e3458606a32b08a4135518f83aa00e48c751938b0616a28c8c31503711ff640c87fc8e2b1c5440986068e333ec4130803903aa15040f583850a821d6c38c879b072d463e13081eaa31b18e409782d28f571eac4128794a317032c718518982de029a8c3c01b002601ea8c2c7ab104a1d4a8c1c549007e0e5a8c0c5f70cf20af28bfc0ed022545f62a581eaa2f718e409784b2a2f3070c0cd850d0e9220c43f05177822645d63ac873990061ce28b9c7ab104a1c8a8b8c64d0ca61bba8b7c1230c3e050c8b6c64922d71d043f58822810719b426840818106004404051698ae616be327865b0ddd16ae2d785150b55452607b81188d7b160c2d640f98a7e173c2f586ee81ef03e407b81b88d771aec36986bc8ecb07848a444278a0e109a38dc71b0ec9459e408879f904a1eaa387c70f0f3d1d9e4128766a2cb001400085850455458e34685ac8f8b1c543e247778e2a1dda3b0c761104e1dd28b0c8270ec1457e2a885531fa11ec638c87b0a2bb1d8441387688ebf20943af515b8fce1cbe405872ea2b3073c0c25157825204b401551558256049c015437f86c20dfa8a9c33b03a20dfa8a8c0fb0575453e03b80790055453612a825304823ab28a5cffd04b63a42802d00504b63a5a8a4c0fb0bde0aea8a3c1a10352061a0f3c1d503cd45160ee852f0562081a8a1c05f00c606e28a0d141228600bc0198e6ca28745046f480391ba145060188037007a374a89fc1cd06e1) (ReplayFast.packedGroup 6 0x4a5e09784b69223136448852958392050a537c121024629ba949c121250d0416082810103714a46022807ea51f115c257528b8026006c03f52878df649760e4925ca4fb13741ea526d844215e2931c36302a606e292dc15507be134a92cc06f251d470627a91c1029e00aa3bbc2390b961dda918c0c12461494e2ca82388afb0d2c93f457b8af6148c2be524387ce101291ec457096548e62aa8618a45f01340fc423b8b3a08ea915c6630d29487e021807aa3d3049c16747b98f721f9a8eac33f23d9053e0a781150309467607d82b6a2fb04bc25a51478f6a1f2c945841296331bd49214b15808601ec588c01d02312bd61ec8af4961b498c3db4b07824a189c41b4af58da61b5c2698ae78352109a3a3c74702ed1cce39f873295bb06a42694ab1824204fa534c56d00ce0eda50fc72d0f391db6007876c828f051c58a49bf9d66094c7d24957808644fc01548e1a33a14320a3d22f028d1dde2cf8426882319b491c4147a4a62b9c20888e1039e051c8f481a90306037c4ab810b228e135c03591c306f22c4437882d903924a1c287441191c22b9c20891c915ea1ddc534829716291dde573927f0823104458c411f845e047a208c9bf247a2c549158b1124de484c470814701be2b9c0e9837915622c5416c8287143e0bdc4ab8add02421042389c7cb0fc2144208fc2af0055047608f811d055a1ddc3894b0182924752208c06b028505460a781510055051e58881470392255a0a3cb15245623840a389bf039e2c4437f91cb163245f428787e71006496c57388e1088a2c042e18b110dfe49f42eb4147a45623842228b01028e02e4558414791c22c4457391c9163249bc92c8a690fc21ed42228b010b86487c2098411160e0e741e58b1115ce472458c84df03a60dfc36986d52522051c5868ab0a3ab0cbc9364b0d8f9e2c4427d835f0e2e046c8ea84b6828f051c0a58b0ca5232b9c1fc8270a51f04840a151c983a64722946c155030d4a2e36584a4a5131444943d21302894a163968800a50718c437752818b9210422f9c5f30ddd49fe2de8270a4fb1684138527b80ba01ea8becae709ae13648be8186a4f31c343a981eaa4ef1f9493ac7a7078d49ce0df926f0b8f0cbc2e3526f89be1bd428748e1a4de2382938caf511c20a8458a526f962a0a34558526d8cca0c32935cb01085e2c42934c595046d3aa61298ea8a4cf14441e492658f521f9a931c7cd09492c362698b0c95cf2c549158ae7068a496a930c7e90a11497e0e5806f24bb14449098142a3471bfc8d191c495cf2c54573925b94d249661408ab0a4af01e406f521d86e248740a15255a2aa0b52573cae7068e494e9158b14a4a31e443f48510a45302e42094ae7963226fc5888ae714d248a458a524d8cf21352914c43b064a137c2d386f5038648a42874ae795ce2c52312c39f0c4e049425245c78cca05241ad84df0dea070c27d87e10fc61e0c3a287f9061a0c2c0ba81770d2a1a4c41780890b0a178407585a90ff61d9c072875104560ab431285c70fe12b9e4df8b1916222b9c915caf505162ac2573c4df0dea070c57388e103a649349154ae789be1bd457391c4a49f1894156482d8e7e04fa3a3c7471059493621680e1017e10c4580524b829a199c18652499d56098482f5247855e0b3a922c23d04d5490e8d1850ea483158c101523f8ac2108a91ec1bd12ad48ee0a584dd0cc6130a91cc3d909a548de2a3923584c2463c919d1a10b59489e9138410a4630f7404c522f88762c42916c15f0cf2134a915cae70a1d48a63f187e70ff2200c34a86c70bad489e1e58404a44b16dc30b86b2a44746dc0bb5221a356143a90fc5c3073e104a90ec7410f21486e1cf83c695cf1f8c3fc87e10f060c9419c8ae702921994186869523e708a42d0826aa3af1f143cc51d58892115c58691c78cc613028e0c1170309469e28691a38d2a46763fc87e2a32f1fc43f0517d82aa2c328bcc1d1236144fe02b80590371256e8aa82d2924b003c3a6483783361fca41ac6f51067137c28647898f121fb2418c1070bf20af2417c6930a861a52159c365056520ae27d917890530d948f948258a86465a40fc543233920664ad892490270d648e3480f83aa4752405c38523ad202601f91a28ee7162c3b947eb849e47023efc03d22f91f4e38291a683c707540f1422b83b208aa1ebc38907ad143e27d850e85930d7416441f983ae07e20fac1d703e907de0eb81f683e7075c0f943d387120f4a13cc35f04f107a60ea81e883cb07540f241eb83aa07aa155c1db05551e4e1ac913e86e30d641b84397870a0e5a229c38b08a50ea61c383a8889f0e2c227445187161142261c4fd0985104628084108e931e4c3a447898f261e220cdc7eb03351eee3f587ba8f171fac3e947318fd61cc23a0c7eb0e811d763c5875c8e5b1e2c396477b8f161dea007c7df001d1f6e3ef87da8f7f1f7c3df472b8fbe1caa3e3c7df0f8d1636405858c9007202c40447b990161ee23d4c80b0f511f3640f87cc8f4f207c3d345e79056179a07ac82b01e91fe641588288fa320ac3e8478590561e123f8c8310fe11c5e41887168f9f20c43e747cb90621f2a3dac8310f691e0e41887828efb20c43be47f79006204a3ecc8030fb11e0640187808faf20643eb47ad90321eb23b8c8190ee11c9e40c87268ea320943a8470d904a)) (q (ReplayFast.packedGroup 6 0x75c1ab87530eb61d643e0873b0fee114c22a917f02221814303861f0246198c26e814b037a1bcc324916f104601343c5819b0e1a02342614c27809a04e403a4c2186c60d948ce4bf784c2079a5f2c585103d2f4604584bf07a92f2e01182be977f07945dcd1a10b512ec65f8824919892e8e96f81e697132e2401a802f17e12e265d3803b17110a5613f829515812e7e391879f07a52e5614685a8971f0a34150893c8a33309c1b291ef0ac6088c1108209040e012c5e88519172a31b461092ff027231a45c7871f0e7204425c7d31100e914665e88c2706ca47bc104822104462ee45d1854d0a962e7c0f1875b0a3230d45c78c5d185d2e7e613823f22d6094c1208be48a33309c5e8836523de2e8c2a58bbf0a8e153428c8223177207542b18207003a012c3a9875b17ee2e7c5d38bcb0e1a0fc45c4808b17612fde62e8d3f1a9d2e8e1b28c2723de088c5e88bb904122e8c0f44bb9807a4bfc5c74ba39772309c1b291ef0442088c5fb8ba2973f03ac0769317173d2e8e6438ba297ef1d6c3908bb917a2309c1b28563040e012c8f7820925f64bfc5df8c79077a30ec09c8bf698f3309c5e88bb90eb61c845df836523de4bfc2b182070096082462e8c35027201d40658bf098bb1cec62e8dbf189a11dc09c8bc51b3d3176241846b18ba36b409c8bc581da04425dfc36523de088468a8cfb19ea120c6854bb997a20d9461391ef04122ee497f81e917a22ee43ad879b18f21d643fb8365184e47bc1108bc519ea0d9461391ef04422efc6854c79984e4bec8c183bd18752f163ac87f7178a4c645dc4bc58bfa0d9461391ef04421b6c3748361177e19848ef4bbf86ca309c0d88563040e007497d83630dd211ac25b84bb0c7a18142ec82bf19cd2ee65e88c2706ca47bc1048223171e00f40f487530eb61d643e0873b0f361fdc8c18ba7177e11ac23e8bb9178a177c076917f0c0e137422a4bd186ca309c8f7820904462f4463c854b1ab24c745d38d67264707a4990d2e90eb54c7e2158446a63b2f4463c854b06ca309c8f78209006607a463c80331ab22f442a5875b0f360e5c98cc75b0e5600cc613931917e2032c98980a28d7b1a2c35e4d59890a35645dfc365184e47bc1118bbe9ab3356463c803317a212141fa83f707d236cc8a58db91aee4c5634592f49ab3309c24292fb1ab20efc6c74c79984e0d948f7822325f631e498a8c73090a32325e8cbd1090a123c6df531b86ca249c16e8a4897a32f4461383650ac6081c00e801123de08241118c73174e00cc98c81e30eb61cac5d3811902c62fc4065931301492f465e88c269aab0ef41e08d549acf010401a8b9497a30d948f782231ace2f442438bbe9acf4bec98d83bd1acd4c6e97d83bd090e356298cc23f048245ac6624d3f8aa24c3469f531786c60d9497182bf0bde36b2643c36506c22efc6438bd0a62b0ef45ca4c878caa477a634c0eb01da31a49718c86a62702240458cc5260634ba988c0cb17b94c3e13882670b2a08f25fbc075077a032c5fb530d8caa15ca67dc36523de08841118ba325f60ef467d52f785ca0bac536516b86c60d9411b92f7046904fe8b5813ea58b4b14507530b8a6a1862984c2b9056e14bc00e8206a60f0d8c1b28d4f25ae3372982c08901454c0e1b18ceb8b3e025c11e4ce78bc2177c675846b19cd4c062c583d2a5ff00cc0188c20a5fb140405c819a913b227416f889ea5f70d9497cc56d00ce081a97bc52d0036081a97ac54703d64bce8d086bc88731d4c3ad87570f3e1cac3fe83d3014610e42d452f181164b9a977c4a725db01741db52eb8116029a974c79b072d4b9e3ad872b014d4b963ac87f70c014b8e1b18365020e17e415f52e183c64b7e65a80a2a5bb2d7c1728b22a5b72a0416e8a74a3a30d8c9344c63a3a20442613cc2718c54b665798289155d4b5e2f782b8a5ab0ca457452d3903e4a1405352c98112029a65ac7270ead309e6138cb506ca0d8432f8300a58f060c0b69175936e26d419589c0997b00f4088917503d1329e2538ca38ac20eda64fc5e501e6114a613cca306ca0d848ef8c270caa32d24a8c95109b22562613c36506c2328c8ef86db0dd232f433092d3184e327c0208485194d327e6518cbd06ca0d848ef92c72592327c2f0854b0c7a082496652d386ca0d848ef92c72592327c2f0854b0c7a082401e92cda59a07a2968c7f70c094b26963820906c60d941b082b9233a17bc6138cbd007a152c0f487590fee4b2431e830123be328a967c1eb259b1814965c7f70eb14b1e1b292c706c22b54507828315414b1e1b2836105fe4b1a964c36306ca0ae42ec85ef0c0a32f2963c36119464b1696282db05c2252a962c91705ba284a961c35b0cca1fc22f9c5f70be54b063328694a57f00f40f152bd834e1352940c0b925014aee0e78186904f209c0f4467982be19e426852b98e0a184c33052b7839201bc21e9288a56b02ec05e802aa5670524332830aa56318dc16b52af868a0dfa956c1cb087a1442955c1d325530bf495052a789be05da952c1230c3e128a951c75d0e9d4a8638491b08d971f943f3881d1006192436585d6a53f070c0a584db2447488c286529d85ca4a4a94dc2e502421884164529984b609547414a939d86094c7da49a982e205cc73a49a393462a4c26d89a89347136426f89a2a297452c12a82531e05) (ReplayFast.packedGroup 6 0x208c3f4850914f9231612c8a670dae0964462868d0af6197c7ff4a018dbe1b5c35a8fc9276e28029e4c05d23e128062a98fb905b24f241128a671c061b5c2ea8fbf14020dfc0e9844708364cb61de8fba940317542e98a0115062a643c981cd24a128062ea8fbf1c0600d4500868b1f8a0fac7428fbda65a3ef2500c0cb1d09231650088c5053a470c54153c98dae4f244ff93cb14fe0dfc0e98935118201b40408e02a7970a0c52953c98dae4f141bf81d31d0a02049e48e02a78b297414e89f2918b280414f88c49f8f3f1c2a893c5276e3ed41b486d706f629729e2d3b714ce3f1c36f86d70d6a4f141128e11279629749e6c28b0542149429185cf116e295c05f833501b6073c4ce53cb8dae0dfc0e98e952793032c45c53c78fce200c2eb53c58af6197c7fe53c395e6051c9e0c2eb12a94efe1448a52a77b06740d480daa777073c0c153b9888a173a9dbd3b704b2095c74a53b79d0a096c7e353af8a4a148c9d753b58226002c05353b3839e036a9d8c0eb26d14ebe101801b04712efe2a38bbea2ef00e48bb4dad807236b2944c1c925110ace29d82b2849b022412645ff8a8617fa613c215184d4b5e01c92d6a3a700bc8e952a783864a9a92cc1c524b1497e21e925ea71b15749c6537d83864df25fbc03917ed4eb601e81e8a62f075498b53ab80760e5a912c4f324494e9e12793a6a747088c9d1538782564e1a94bc639252d43c622290f09ab301046ac52b3865e4aca92dc4f124b549be0e1926e882313bc20851db870a476a3b9c1d90ee51f7e0ea87de8f271c0c3c953a9833a06a407053a78112161411553a587ba0304212517d8c7245f29d1c5510caa47ea9d0c55d0abe1bba9cfc1d5273b1c343a981e2a347137c8d152af83a24aba9cdc50f0f72104a9ccd10521fe12fc87948f191e210f42198b6691e323ec21788f0a72f011403d539580e60b8494a53938a6214a42b948f58ce223d21d9c06507654e469c883c1077e43729c8ce4f077639229c7c1a7033e061247ac15508c613c426848f391ea23cc219843f16d523ce47a88f3086223f29c6c58f0a9e14fa47ac43d087610bc47a538b844a02029c4c06103714e1e0fd82d4a70b4e1406980d11bc14e1672d80cb1de14e0e0e780bd03714e062f982bca6ff141c05f81b8a52f4a5c097846d09694df626d850ca6f71f5c3e15379868e47229bbc5cb0a7d4dd636f8426a6e71b5c36f86b2a6e311149b7c0bf26db074c07050f1839e43c21bec1d106f905d60e18174816b02c405a872301454dae01e898299b3361c2508cd8a6d3178415647138df6072438992a497af03b45eb53678bda119a9b2cbe102de32529b1c31105a54d8637d929ea62312fc9888bd08cb319649a5535f885e2c3a9aed2cb03d14d6e01e8110a6b3016c9484be997d212845fe4d839b0612fc6d54b7d96fa27b2126c24d26af05cc05345ff8d1617fa5becb7d09b62e0266bc2610492335a9aac0fb02311ec61cb8a1f014d1d362ef8750889b1c342268750801b12fc1c48bd10f5e1ec43e2874d001a11529a9c5050a0e32dc9038d5ca6a3010c10f932aa69f14142819326a69b01748fa534b8a0a12ea9a4ccb9240e35829a3c5950b7d4d1625f8c5ca68717bc9a0c0fb0579467e0098023233d260e2ef898322fd27662818507081612fc4ec533f83921bec2868a239446192299ec5e10c0d4c9628293250c094cee3d5880aa673160c25f83cea2d7141428393228e2b1c543cc4be5849e2f92250c5030a0e127e04b859f07cd103e2f782bc881b128424f840f081a20da05bd16b0f3902d605a80b70e194cde28285032371482628285030a0e0ec41d9852d00360f9a4c3c0410f15260e9048606922324444c3897f09be260a4c3c4db09ba261a99ad1b909314cce16a82b8a66346c45a7532f81b6111a996c80b143e4672388c7270e214cae02d807ea65309cc0fb532781fa119a8dcc39323714c9631e84baa64701741d953218f1e4c7640e864892232424488890aa63301540fb531784c21f7a988c51f08a94bfe8c784398116160c21c52d784ba4b5a97ec1130e721ca28bbd177231d4bee2ef88248ef31f1c3bc52e98eba463a971c25d03d54b5e0b6917703d5474e06680a8a33b022c05143d38116160c1e9422d8b0a093c116516b8e7a04426d6d1d3231d359e31c92969ab300e40198dd89a7f475c1cb4d158416079a3aad1610ea933ee3ad879b19cf01042a68396990f14641398cce98f3152c2f081e9055a1d8607287528a3b14743a981e90a2e144c156876103e914763af80e50a3931760798c5c98d3153402081ea985f15340208c2e98bb179422a47f3a5fa1fca61dc36306c2296c52e8329133d30be99081ea984316142d64c058fee1ffa5eed2e910292f5e25f8454970b1584977451d83ea1474156408d811a2f723a1cc2f10290d5e3af81f6861718149048112811b0a9c046854d0a964c1a046c35717e230845eb92e3180a03b45c2804106c60d941b085df0e8607a4046875b0eb21cec3fb81110226181430381bd0615306e02093228e87082c28c430b85ca0bac185832f16350c2e2fe92e3054e0d8c1b2836105ca0bac58d81490932135c0bb87430f060c2c95985dd0c0d0d5e1ab8c1a985f1e6c8c1478ba642079a046c08d03d1130e2a7857286af0d8c1b292d6811b177c076838b0a32))) (q (q (ReplayFast.packedGroup 6 0x225c45381791bc204e438c4e1f9fb237826f2c5d30baa4f6a6eec44704f3150410485531ab2079c3ab87710ea61e7c3b388b70ba617542b886d728460d9c29285c1244e10247e38ddd07a64f6c11391b103da06ec6f282a3117e14443f0876f0167079c3ad872b26c6028c05982789bcb17541468fd9274e387c72883dd047137766ee8ed1077a3b5c76c48b78ae2154c36b94230b8237941128223116e10b422384191f8e397c37c93c6916f1b9436b91b1033e0b548c38525116e3f1c11c88bb21fa42ac817905b05ca4fb245bcea11dea50947568273087e22da6f2c5710aa61b5ca1185c11bca10b422384191f8e1be42eb880d0fd24f6c72fc6f9085a46c48b281bb080a22fc26b850a9bcb154c6f28e5f21fb034421d88be9cbf14942918e5f21ca0ef487e85cf1daf10742004de59bca3b5c1e08ef5088e106c1de8ee0a8470a5445e541f808207a21abc3570ea5500e00e807aa7b70b6417b93daa7e3249c94e8a50a2cb0a349568a50900316142d487fb10021d9c3ae916503cd4c6609284a4a2b7072c288915b01a948162ad9318828b0dcc0a281d3240a1114913c5250a46173a284c7e90f76142428884d7031e489a3e8c1c1066a204a0a2c25913fe082c0a293c514cd1e363e8878c93ff0a3c9e289fea75f1bfc9e38510a6c700e48759304a45700e405290eb996a079a3a3c14b0e8e48aa529ce6721d60ef48834a0b8cbe15ea502d18507a9051612a914d04a64ebc7504141828a06340a048ad84aa094c767437384f622b44ff88c1050a294a12cc6d70dca09641b98a0b27e22814a0191b122be067c7c7941f26c60b542b89422a6c7149429186e500b608dc9b18206a84b461c11c5423a8420a64a06540386e6149429194232772154c7c785252805508e14a8372a80708e404b84009cfb12ec23484b682af055c8a74a05a7e2282c1b986d728063e3ca0f93af1cfa0844502521d8dfa4872a10c14711360b9446a541fa5323ed2502ca051439507626b8406a81b051c56d82e512a90a5614a829705320a044655409a8120a5c1408aa49bf708741088dfa94170dcc9f8822514153e3ea068f8ea40b1494291920501c1506e4bd839f12ed48760e3921ca82b016425b4e7d9f02096c73e427b84f60a641408293115d4fc6292852327e25052517c4ef0d650a3e1478a05852e0a041498a04941715ec32f914a851f0a3c517827d141550660338202a82f2d1c2178b58a82b50441b954139c1a084c7be5411a81e501a8b6c62122da4962a07c2990502231a7c7cf8f048a3a52a06c25b048e39faa05cfef048e3e2a1b8d32106e123467f7825b1d190a464b891ab130909fe0af815506a509ee13f88b504f6234213fc27f0522282aa03d40711bd5026579827d155d4ff65798b0f12aa4ff457f540784fe2aba14ac29511da09f4468428f851e09ec560540589d2115c2485403a2be0202a00c0d11d214ffe3108121106d4fee0e693faa7fb071c9fdc42f232d4fe602d805905ad4fde18882d6a7e73a340658e08a7cf1bec9eac1c90a210dce53386d706e64f549e28571279e4f9a9ead15f153d22b64568287053e22da1b9d3f305b20dcc03582250af60be432f8ffd0baa174c9ea93f5924e0a1c48953d5a7aa0a1c5248fcf14a14f564fa89fd1f9f048492e468993e60a1c523437384b24fcc1b982d927aa0bdc17e8689028e1be47e785d527b722ec310864910461d047de828d24b2249a7dec897117e07247de4fd9851a01bc4934fcf9f9e38441e083bd1fde3f6420d8446a7ab0dcc2bd865f0d12154c292852327b64fac7fe93d50baa38248aec41b0b9d07de8ae81f6915b22b414689f0a7ab01bc9ea53f3917a149429193c5044a4fc69dc80dea7df225c14689269177292414688baa7db09cc4935275a4ea1eda9f5ce0d1f9a0ef47ea53e79f6a17549f38fac894b0e7c90d84a50f971f2c3d253e980ce47c29f3c5250a46173c22288bca7cb0b7c49553e3a4364f869328510a7bf1bec7de53dd838e465a9edc897053e244a9ecc1c31f794f5e90a8510a7ab01cc45653d3839a465a9e7c14724c3297417589288d131a24928c1af01b5481605f85cea35748148d58792a32f1c0c9288792a2bf074c8d84fdb8cce465a7e3c8c31f8b0a3452a4a9f948e0a3445c4a83888a038a53bc71314c122f653b828d051622f253bca4b054222da12cd3b71f8e299c36b825906f61b7c53b85510d6a2a7c541828b14ad3ef65118510953f15442ea85250a461a347db8ff106d22a7c9dc88bc953f0a345254a778dae096436f85510d6a29ac2a98fb90aa23f2436b837b14ba1a2c7e285d51f7e0a84742803b07d63ef2500c72d0f3a476a12cc55104b12316395919c8d13149429186ed277a4dfc2e7436b8e4e1d8a12cc2d90dbe1b5c35a8a0104b223141b58a9d0d121a44346915f044a15c47098a9b0782192c411926115290dae36f86d70d6a2804462825905b217542e9836b05fa0dfc17b81bb03a63f6c54f8a9914ee4c7605485109fb71a347f8915f044a384c223841b077a3f6a1b5c6df0dae1ad4500836b0d1a4c729e6c6210c914c7612c8a6a81531f94310931c814b02a400080a486d7174c2ea88c504b20b642b893cd15062a7c1b5864b10461fa42888a98a79b231411285710baa174c12c82d90d224f349e753d181da1c329e7ca810c96) (ReplayFast.packedGroup 6 0x2434756898a9667518c57849c796462ccc4e38ead165914de1c88537292702fc21254918df61bf45ac43718dfa0dc2a47c0bd00d151d6a3a8146a5bb258c16f897096632cc496e548d809e0134811548b88b612caa44c1cd038607244835487a06e09cc82f54858ab60032a41d05d04e640d2a40c9bd15e60cd458b547f8b3208f29c8d3911cb6438c1de90f8a8fb04e47b1547b8aa250c2a3cc553286151de2b283b0a4a3067c9284b3796c227541978b36a8e751cc4a55469a8d22bc2a3ac2eb28e72554a38c28b12754bde06f84450f1d25be4c2896f0516250a159d3870565192e97b864a908721b40a382eb108551be1358271067e08f2a36c96f037a274aa2bc5ef28ad51ae0ef826aa8d31bec56a931d136d1e4e2a794308f1f1bb436f86eb0dae4e84a1885250b9d191e8d5879309ae1e3c9b9881d0c8d185e30b9372a8cf1b7c372853b0bf61184015546593560cd455945378a6214daa31cb0f28970a2c55651918dda1baca2594072321518603083b4a8bf024c0dc545d873e2502952d2a5089219e2a2dc493093617b430c5459892203f408c5457a81e125aa2ac4e90999191e2fe8646a427067c909532185d64c829bec4dd15993f6e27d8fdb26f9514e40d93cca8a33e3c054544f89b6052c415544d89d219e2953c2e5154143f626f90fd254d512e2cc8236a89309541298e78a88f02cca18529985ca0bac5914a93a5322a4aa22c25104ae3a0a511d2150c3e288a3ddcfeb041640aa3c8c7bb0f21385e70b82191ef15106217839f28821442a21c55d0aed51063dc9228a87f007c1da4413817210bc209543d83ba089aa1dc2191c3150e629785350b9d4c8630f81c70dfa0cd49908812827f0484310813ea86f052438b5433933e0ca452d412b85a60b440958202a85b056c11c414f89ea037c07093a9029e061402192b4a42706bc07040a98152299a22cc459096545960ce837e815302a449445378a6e173a054c0a928551a26909850c815302a48b292ab0d11489e0e780bf088a03828a9c45d07b21332054c0a928552c36524828b14d902a6a1680a9028e299437c86d722a6472c2e084fb039210ec28887e114b229ac9138a5a8153051ca1680a914c902ae2c785be81531be436b916503a60dfc8af82d909f607244cf80a9067a29645238a5b06ba04843108b0d029201ac05584d728664dcc2fe86451046206c0cd877d04ea0b22054c99f14d6072437c84df14b202a4286543583ba078416854338b82168452b54318aba15caa17c9fd050e2942a16d1650dae1a24a14942a933b0a2c4ce542b90b62972a14c2f722bd4dde2e69376827b484c09e45f9825e359c2fc82d6a84b12e4a1254278e46029aa12c459284712cc257812d07694bde1c9838f095d4b6e97b92daa81f07841c985f90a7d10ce333814d098102c621980b10825192e8ab84b48c8f192c35f8646a81713cc9b9505ba0b6502a9ecc6210df64f62a03c09104714fd61399056a7e3069c25b505b84aa416a9cac1212729142e0e481210a154fb605c8413824a104a82dd05b04823fba470c8e125814f7617593dc88270e7c3138412a7b708e404880daa7a304849e5c6f524b94f1623584b6a63b070c98e53bf885e297a8a6c2371f1f45347c7529d82aa13c426947118e22029a09fc13f0c894a561888236a44f188496152158df61442453c8a7028d13ae27584d28a1748542855221825e0b5a149d3f505260a0448a51fda3fa143a8b2d40f153d43f68db850c8d131a241498281140540be8178e8304823a92817c253048a3e127eccb0f253a2b6a7e3c147250e2c3a7dec05d08493b6676c8299051a294276cc8cf050222fa586c1210df24a543a088232799104e586841296630bac16e8b309daf094412b8e909d5b137c19a91aa9d4310d472fc1c9275d387e38192210f2502ce2a780b29bcb1bfc28849ff852a22f446093bf14fd209e4ff828f278a4f2c53f441b925a249c145893484fb09f41408297127909f64b8827d128909664138074828b01041cb40b381660514112841a81671b5c059915f281209626eec43116892c762188b1c95031884172864894eb072452bc43b275d096612c8a669177040c0dc4259883605141128258916f1bfc21d925c914f4a7452c4259828a15c412c485b8516291a12cc6d70166457c0a2841b00f20964111855100d60824372885b05162944380828b044601ac372843b279e229c49b925d0236048416a8a74914f073421d87010dbe1b5c2e08511232e1f943f38325103a200c35a864b0bae1a3452b485b83aa14ac294854110b624b453e8a8103921bfc21d929d0a2229b43f282d50e7e1e9c08d812f22aa04f41e38a7b010a00f49d683a50e264f443a9489788ae12ea20dc5250836148c9dc80b28edf0a2c528441b81be02ca0bcc55b075102ce12c81450166501c0bc4419825e0b5213cc4130f6a1e920bcca670167503c36b94230dca15c445b85d50ba602cc0358225044646c40cf82d51f8e22ec31093f1051a225c1728fbc816722dc2b885530dae508c1b382090a8217043728d5903ce1d4c3ab879f0ee209e46ee8409083610647e3817907a6379411391b11cbe07b40cf87e1080a1dbc73e88a701660a8a453cfd91ca505e67e3841908361b5c3728de506f646c472f83250376067c0e887e3080a1d1426b8e7d1c3e)) (q (ReplayFast.packedGroup 6 0x27b62ae930c92c30b9c16d896086570cac4f649cb93962cd25acc6ff0dea2d824f3cb77170213744f3492396b2248a9b5c54b26d5309e0188c269c37166470d4b8f8b422e3a22cc63108b14f3637c94908bf318e42fc52298b9248a25fbc54717ed106631c84188adb15b4a0c525b8cea496a226c38b08991036280840c816b021c05a411d824204729e3c05d28294f1625b84ba827b072409e539b802a007403f53718aba4d8e2a98576a63b005c00f807ea60315742e752b780b64ada97bc4e10f2f1f5c3cb52db82de044c00580a0a49300fc0208f16a43b0924617505fa43a417a2b3c56704012d665ac8283053a2b3a491d2491459246e491891b051624527c0c6ff278e143a70dc5670b9d180628f86009c23386c7da8f811c21386e96d8f81041a386a96dce35041e40727c0c21b042a3e0290ed21d1f1a093c748505fa0be3c0c1248ffca2bb15948ae52d9811e4c02492c05512494ade2b38202a5331fdc944c5df0c0d4a1e2ae92818a9e15da92fc28712792d665ac8287157d4926521828b141148ce6b384baa44f396c7f5820f205548761259248a403098491951978bbe1802744ce87077a3a228b7c08904924b828adccb503c53f6e2a381e89fa315344f54ef5807a4bd25c7c5451fa1234646882551dea094c468490b92162e3a7e3d2db12591ee63dc92809d5707041b84ddda53225c249bd2db27ca24da487d3c5097504fe172813e882310444874b8fa91251b2208c2eb08212cfe16f82eb12c52b2e3728565284651da511c1cd038e211a0bac14b09b605d2448d41708763772425c84b09b622424f5c24926c5274e18e942d23ed242ea4481c70382242a4e5c9d306560cd44e549d3967e0ca44f549c988b612ea4e3c107092d1306331814b09ba1302487c9c905ba243a3c4d26f0f122c02375c3bd1da5050e37686eb0b3208f40a18091037126061a3827092b7077c13348e5867209c23bec05503f104be36b9447025e4abc47242a782164ada097c12f288e08fc36b86e50efa239417b837b23620ce41a381bb033e0b4c153898112b6262e4d5828d1379256e0a3895b162e2c3c572887510f2171c419495b851a2acc476895b15452606454814711ae238c46e895ba5661e24419c6f310651df609794471302239419c83470efa051c483895b15b60a34550495b92b604841ae89bd155e2b9458b80af02921bcc58784df1055256e17288ed0882256a3bec89b11aa237c0a3942111521be447188c711ae514c3be8783253609cc580495b839648543f084fb12b62b6c4de8aaf15ca0d7409080af286d2606a23879304e125d647688dc92df0734288495b839648543f2881d0df60a349e68aa0921b0d1c2de84f32399241e49d828d12a923be37d8a2291cf051c46c82eb11352396475812f11d10dc631082df06e105e602a8178913b239c44e82eb05ca2392473c8ef114a0b7447349058dea4e6a476caad051a2c3a37ec6fd0df223b2474c8e9118d23e61d6806891d74b64150828d154923a646f828b11b1238637d806f087a497c0cb915a919b0ef488448a391c223a446648439146210a470c8eb051a0a245a848a391460a8447048eb957a0a845654843908623f2474c8e9051623e2451cb5905122b3a44fc8a3171e227c145889891c30a3455f48a392e2228c1448944919f13a423384969087233c14588ea904703f424847419d3a09cc75546c5833e0b52323ce5b28fa429a30bc8df087a2c3a307c1870902060a29bc583177d104648382df12090c2684283bb21250a4621d843112e904be3c9812e8327137c470412fa5ee511c36b812f2386074ca14833904d6064c909842d0522255436b915f05b2511c95781470df2254c481931d128d0a460e994470dae470c19c826b0326484c216811b22be0b640358fc7288e1b5c8e1833904d6074c0c99213085a046c8af82d926f24abc03585c1028e1be4943937113762ab45898afd15b24f84571412f8f1e489c097421f845e02620c9c6ed0dd651fc0a1920082af056c0ab412fa88e51ac97b86e5028e04bc9e1821f03260c244b78971121a0a44a44919727f6136c216897713024ea4208430995e61b7c36b8b3327ba46ac21684d70a6e185c359860f26ee4ff20c9c193288d087e9e1948115e6087c4c5896e843f2bcc035921d023604844e3826b04e20d44188821e825f4bdc097947523be210c16c81470df2511c599843b291214443f08783061209c4192834104d626dc57081490dbe17041148ceb02860c3436284eb1fb50c26a23946b00f21b94138835104d608bc188895a83270c94138412fa8e64bdc0a39447251252541928341025e484c135822928fe02ec07081bb16661be43728647087601ac288925d28d21f840c9878315c20c24153821f85a6087c16b412f80d61bb4375842d01ae036409781b904d6050e049947e825f1be408d9287243a274c0de916f02862d3c3a0812f10464f34590549584e2511a944d2f7028e511ca35806b292a14dc9d48b33242609ac138832506a208bc188914f0df2525c21d928924ba042c091810908b62bb2a4bc43b27b9525697b814700d6511c21680d701b21bb4375826b04e20d4418a81b902364a1c59953e1837a0d7c0a486650c4214043f94b5da7c20f1a29bc38f0a6d2cd64e98b35065e2d727edcae115de26dc1ad8fda9317) (ReplayFast.packedGroup 6 0x4a3c01c92230a0a141c9038cb926ba35fc2508cd5284709cc447535da6ba4dd69268d46a6bb022c1c480cb251e00e491181d501464d26391870d15ea4af62478c54a51f1414283804d009e4d22926c5050a0e0ef42538d60a447094c60a520ba756482c94451d78a964d749444af581da03ac57a4b1f8bc2177c57accef266e369a573c0ed15bb177c22a495f808200fc787488f8112222e44585150a2607de0fb822a9117079c1ab87530a361d9c115435786ae079a444c19f2361185631684ae8bd71854306853e8bd3070c91144a78ac20ec20aec15d094d0186647842d00c2475c2748af48a83074c1bc441f8aa215ca1fec3fd05d60b7c4af43fd92da0b9458f43e3a96e10a2030c061085a0f8c1fe85270bd617b42f485412972475c9ba841f096627b4213454189fa13ec1ec8b0887fb150427483fc8a830ff41f1806109fa13e427d842d111e2234239847f29760eac2a093770a7e222436e86e90c5a43b2444c4b3035e06c4213859b0ddd0ff68eb83e3085a0f6422b924c87c74a3c27d84ff1112222c27e8b6f00c210b456e915307b2493423b83fd0aaa4ddc57383e295bb13f427d84ff16de0f6427e84fb09fe2dbc216856115b90df617c837c87c752ac29f83e309a54a3e27f84fb09fa13a45b748878ac24bb2442c419165515062a88060894f05640154061a3ae129c2a0850109fe13ec0308b63110a221c94784e908ae18d4a5584630a7e0f7c266528f894e13ec2808061257a13fc5b1928f23ad118e2319422a57b13ec280806109fe2d8c2538561257a5154a11c6312845515627d850100c2221c44284ff16c6475c2a094ab0a7e4af41ef9454a57b115c8eb4061a57a475c22b8060a95f1b5ca219431044a1982030d1d707b252bc2a0842d0ac20182a57c4ff09f610b4a5a4061876e0184a578426a57b13fc27d92bd16054dd60d381af26ea135295ed1d7094e10b4a5d94bd0dca1b7c20e92bd096552f621691d7297e06bca5e54bf885a129ca5d91d709661b7420f94bd87b2109a20fc1a9083e1352a5dc4b1095e06bc3728428a2db0b948b654b98846109437294b7835e12daa5ad49311ee10fc5b94add8846109436f8adca49b133426786df15cd328e2b084b6991f140427d8afc82bf057c92644a789fa13ec584850109f62bf42168c8f194652d421384230352129c27484cea96b323c65186df08ae5152651c4ff09f610b4647850116c61504a5784270846030c65154af89fe13ec444850116c613f45b7888b0dbe4ddc22e9454a95719c433a853ea953152c3479288a6f75054261534d817e10a28ebc4fd09f62c226e0c4fd09fe13ec5b74da18a0213fc27d83d916c5358e3ae8bf69ab750c42b985610851323e27d8c8f09fa2c22647c50109f60f6457e4c898abe18c429f4c5f808a49ea627c16f0f5e31263ec84e28f8f1f1c40a43d78a0213f4047858b07ad15062a985408f7b36bca558b908a8315043de4bcd8a0213f462f4bc189fa13fc2ef844e8a83153c2a08d4b17821d6c3df94a917e52f062a78d4b18ea463c5f94bbb89fa13fc2ef8b9126f6113a5c8c4fd09f632222a0c54107820eec5e68b911782356c64793c9008231ec6d0839700ba14ac29487950f3a1e7c3ae8daf1af22eec627804301fa0f740154bbba62e303a5c8c4fd09f631245cb804118f62eec2378b9123061e643ec846919122f1a63dc4fd09fe3702624cc491ac631ea6e0c5df1b82202a6b1cbf904c230ba644c68b09c1312629192ed094e358c64480410a464bb4253805d10161e743ae8c0717ee4c5c10491f51891358e2a084fd09fe177c22787c50f320e5c8ed8c9780822f7a5e6c54f0a82148c27e84ff1ac6325c5e68dbb25da01042538da90bbe0e5c6e0d1d7089d36be28084fd0b060f3a62fc08b07a11ef69a68c5f0f7a354401f83c107762f4c6e08d690ac24bb42538daf29621f143cc83970a9a326a3decc1d269a317ca5a87bd269a317ca578dcd2953140427d94a8a96b13f427d87c50fb252c46d784711b9252ce0b784e2a96313f427f80ed08a152be28084fd09f630741fd83f11b9236140b7808b09c652b61e894ab8f3e1f52a53c0fd00554d369a694a6a95317540688442a69b4d34a548bd2a69b307464d8253008215341dd8d69269a08243c554a98782529e6a884851b8113de2f282ac869713dc1a554a58e0e0deaa51c58307a934562a68d14a9431bfc2874e1f839a387aa4fc3650c5e1bba8a1d143040d5276458806f122d526e03980711135526631a84b484770c5c11d54978a5a14942bc52cf8a964b3aa4ac39f16d127761cf89dca92317d42f886eea91317ac2f486eea90308848fd51538ce2454a686c66f064505d619a81749a17343468581b88c5718ac314853ea8fb46748b983d2a8ef1c248af54758e0a1acaa36c1cf27761ac40c254698c5a12d2a29c59307cd50fe1d89477286f15a437750eda74215ca734d42d0af523ae2b18226919b43b44668e6891d323ac474536785420a2c457449389364d9c249542d844e50a62b18572a83315842b954178a6650faa0ac5230a5a16fa9fec07d00ae017421440b18b8602c29f2c3b700c2109a1a5c34b0b7a1aea9f0c5910b7d4e7627986ba96c315842bb45758a9e14b42c891bd0ae92cd60ea820f009a4e724cdc2211415264e10c8bf6931f263c4cd828b1325)))) (q (q (q (ReplayFast.packedGroup 6 0x177c9674747882e0ed20bbc149065e05da376c4dd0e8d1b6e0099244886f0894853418383063032137c24b0a8e082c13985d51001060e0c18db9191a098401c826f0a320d8c1058bf70ea61d6c3b3872b0d72333c67592eb1aed060e6468b87009a060c6918363034606ac1b084370d5a0d442478489030910de0c18d23115e333c1378b87009a1bb40da8dbf0a961b6c55683f107ee30342138d8f049202243b98437154d1b6e0c18d23115e321a137c1831a460d8c1b0816306a20d3413785bd1b7109be6068c8d0a8e0d841b181831a46058c1a8826f0cfa48d235cc273274d09be1b185850b06333c6758d768307068c0d5832515d231340c1826f02da3032137cba7064a1b8c1b186db06c226d44db826f064e1ae42de8c3a84df2e9c5d88ae9189a0c941b186ab181a36e401b826318763234137918f19d61d6c6bb872b25d52ec65d386e3064a1b6c35a86b7170e0fec0264ba795d231341928363034606ac1b092c718192ba66468b87009a123c5c3804d15d211e46cf4ae99b7e0d8c1b28b87009a146437186db06c22ba42458db295d3152c19284d70d1e52a435b8af715be2acc40b8ae903de1d7419381e49713022c9ab4b87991a30345c48b871b7222bc90e8cce9713348c12e8c2e970f30348ed879d0eba463c6464b39868e0dfa59ac50525052c8e29785270af12c7e22b944c82b3056422f84ce95eb152c97149899662262255ac54d2755292e02194a694630d74090874893ef19bc8e64937868e5292465d41523fd0df6384837c919308d4048945e8ed3151c3b444f781e613da3b0c0f30ec213da462c6e5256e0b5245ec56f0ae214fa45dc5330a5615ca44cc969086225c2447c9251f8d1dce01c81eb196a027a3b4c03904c24bfa28ec54b2455144e29685250ae5091e1b281271176023631782d2809b091c046804d04d50aa620b93c8848f31cc5f8824701962e9c28982a906c633ac697804d1a9214645fb87530ebe1e7c90283d31a5210249e44247848e144e28c820b18e50aa628c836506c20aa4141828703de2c8a154c36319d634bc0268d4917e2160c046823f048e0a3463982898a8e2ee45fb424797e20d8c6758d2f011a08fc0268d4918e62fdc0f9c03903e323143ad408d809a3524046825b17e102360f9808d19ea4c6c0f841f3811a33d40f88365051629cc16e893483e314641b1836506c2292c5368937058608dc11a8cdd0a6a2f2a046c363009a35240468bf103e2091c141828b046e096c0f9424783e201346a48bf104b614640da81a306ca0d8453681ef13ee091c45e822501b5091e1b0804d1a9202345f8825b0a3207c41b28a6d03de0d8c11b81f38afe2efc63941f1809a35245f8825b148d02360268d49198a24dc1238a46809b013404691d1198a24dc1218a46811b01341b1808d126e165411e8bf118e600e40118519041608fc0f187530eb61cac1548cdd03e2467c0f941f58046004c08c41f398e600e41b1893719d64bac69741f186c624dc6758d2f01160e2411f83250a32075c0d1836506c230d4518816d01d6027c386828903e2270a046cc73047e01341b1808d198a33ac2ca8d2f047a2fc41c4808b17e200e4011851904160aa466e81f503c614743a980090ebe07ca154c36306ca0ada0facbf106c62a8c28c820b0072078c1548b35174e07d4062918683eb1d5c3b8875b0e560a8c194809e811b0c941148266809b146468c88af198a24dc0468ba7009a084c464823f17e22e244478c72811b34644578937198a14641b28361011a31cc105824113e2292c524822519ea0b74493408d915e24dc6628519047e2fc4639808d262600e41058d2f11321dcc02a87690ece34a48b087530ac2079c289854b098607d46a793070cae0b0c67a48c997e234644578937198a091452348af84ca4742046d30318e62ec401c93130a3206d40d189370416226402a8d292792023420b8cf51a6a038411280d1115d22666628519126e082c445408da60624dc1b293c9082e34d457a808d17e2034446482dd1131023628c836506c22ad446582c301a2023466e4af5a79206d40d18af5082e038257ac1b527921bb42228426926f14641398cc4924b0d9c49b478b8b924fb2029c1b7034a014a3c2c0e111e507660ec80890e1901460288c94874f075c49241658a0a141c253405180a2351c9118c2e80a301442a982090aee158c1058cb880a7038428388f280a330543c58d4700a235fc1f88dc717ee1d5c3fe84a119aa16142a3922307d216a42ea8d9680a31e2c6a380510a96372c2418db680a33054045920717921e2c6a3916b1ac200e491181d503ce014c95e80511b95014e62a84851b6d014658f92230072079c3ac87f70eb61cec3a987c10ece022c1c381d5170e13e42838af5001e4b5c65e81130c0e4b3c02a805300a2349c0de81650e2e1d2c0cd87e10f0a1dfc419929b18f233bc959933723b2369c66a845306220e9c59c52bd8eb645ac6b08387257a2bd4007805519724a3e11193588f17305401c92230a9a1e2a903cc15240e372c2a5928f1afe08649ba84a119aa0fa44f580cd1b2d4a3e9038dcb0a96305410c808b0072488c0f3875b0e56493606580a2a40f305401c922303aa086406592071ac20e1c9ae8d7f011649346a380a3251e4d229aec4a119aa27ac2a685471a8e0fc46e352078432) (ReplayFast.packedGroup 6 0x649bb414f8032053a8e0c019271946fe00c92b4a36b00648e049578032255a8abc019237d455600c91b481f3006407c514f80324552802c01922ad3e2e00c914e80570064015453f803214fa754c4f523a9091612282411d5109167c582451d193c2e78590048beb4ea404c44c58bea1314233520b803245c42ce85eaa40f1a2c2d5520384d65142631c7f70e72318a8cfc6070a3e207a785c25304aa3c2a602cbe5180a17fa65ac39f1969365e0d58d968327070c0c94a238a4e467a1c1c1c307050e3e1b3838e909b288c42644638a5e118a7edc03d1fb528be3368a2e9a2b010468a49ed8aa227b2159c53d0565459631491649aff01046bf4611897218424b7c70312dd349e3848d2689d719b42754af580722bd28fec54927552d663818b58a2a713a48a943e58b960f92622c061188934de0308d369b2b01846ca4caf80c232ba672c06119c934160308d04990701846414bff80c22ffa6ccc0611b3135b60308d6c9b1301846c44d9b80c2366a6c8c0611b2147de01b92daa3b3070c8fe41938dea064a8e6c53d28cd467e2979456823b076c08e516f807245ba208c367082146462cc9190856718cc15951658a5e5092750c5c31d4120ce0de88329a3f02fc2134a2390c60a0c14388828eff07840ee82fb17e10b260308d1e83371884090835f09fa05340cd93ff0efe09dc164495b944622040e4884490ab256c42a88770502218a8a3c2fd05e13e1e0e8928c9d4f14ac29985769a1b1b5c0d091b0911334341a6484b9096224a43dce85048a3e1a436c24104a63a9a433c2d1059e1b54444484f838620ca41fc39f228d08162b182230409183e25c94688827011403e43a78ab60e9a079c32f15ed00a676590cd02de3d1a00cc01910f620fc1468866803321ec014829d041200644364029a72603cc43692ab109d00860e7860e80334e4c384939300420064014915e80ff1724209402980fe197c0145109877a2e9287ec2230aed03ce0798866a1c3156c07683a6a04713cc3e94fcd8c5e0b52286c6f50a191fce1af87f29f8f1be48b6473382420b9439992589f0307249eb4ed789761242731c7c110224a22727c70722bd372e2e494409b8f10bc90d4dbf865e480a3f9c5c90fe52ce63838b389b730e7c9144db784e209ac19c823c9b6710d42e18f809b4f18bc3304d97835a1bba67ac21704223df2677c54d283d2fc631782d0930f4a643ff45e5844a15da29dc1d50072022c93c453183aa151c2c192a303d514a62a6898687271e7c5e843918e12470a1c7ccf519dd0e3637a944e80530e340148fcd1da60e340148e4900660e3c104839121c2094c0658bf0871f14a4298857687071bd487e42f18e120dea014c029071e0e349f58d9705e2363c1c183bd1c321df43af87531a2a094c6f0438385e2363c9c98383044e213a1c1c38d071e4fac178839321fe363c6cb86572212177c1c142f18a5214c417882210aed0bc61c6838f27d615346cb80290a760ef410c82f1212514ee718838d071e4fac10b854d1b2e00a4178c5290a6207a43ac88670f0215cc31e82f101e70a2c43d4029804214c41608207071e0e3429d82c100520aec9f585e51c4e15346cb80f28bcb0e4c1c783bd21fe14ec1608029057641a42f28035043236cc6d383838a9a0e3c0f493930eb218f432b87f7070536ce16080210a62081a1c1c605221103ce1c98e6301e60e44729838f1c9e07541c18d8f1c3207a402a87530e1a022c6f04da7871e369c1de906921260b0c8114da79c4e38c41618e188a6f095429b4d9f891a10126cbc035008238326c7d413041650ea6bfc54d03cd35de36e86d30cc11df62ad877c9ac307449544d4f868e49fa6a4c6651489351e2e3926e9a6b1c1c19e916523ed34be19792c09a5315249054d2785f20dea691c2f90c5e0b4c0cf83809a333b5c7e14cf5866a45d2677d2d522e91a6e352869b0ddd3376132835499ab11149f44ccf83a60e02662c1c9039a25c22b6c56d010109fe13f8319239d32e619f920c996b49d4914421f8daa457a0adc15b043d2c660e184db23f915b62bd856d088a4f22522c4df03862c62519c5690c5a4bb2429c59d062e08f22b6c56d0ac212e497646db899212622b6c56d06c2074c9d4921326fe4f222b6c56d00ba01ac413892310a606ec03f80450ac22d8497685250a9e154431686db04d609c41888bb105fe19843788a45283a28ca522c43b191a1c62519c39d24ee143a429c0e1017e4f22428ca3314252136429884d05162142519ca1d0516280a506ca0d148a0a2c5194a0991660a345044b418b1e1644377429b96822bcc14d88de96832d0446c829f14252d0614e9366966f16ec2da853e939b50047f5479187e6126a195cfc304a63b32194cb370652273419a8b4086530ca419544158f22105264ac5252615323656d895505ba2bca634c12918d11846316948a87cb03041f2460b8c16184429f4c87868a479a14dc29b14390ee62b4862d077131ce279849a98d318b42594c55816602aa626c0d1260930ee1329252986b40641399040919f233c24d43e587ca109a60ac75d18d13036068825300722fc604592e09797070c26d850e878f10ec6f287e50f4e10ec1e34bc9839648525dcc32504a24eda5d8c63924412e9e118867706452e1e20b93e895d314bc2938572915f016c111807e9003)) (q (ReplayFast.packedGroup 6 0x1b9c2818209041a086c6568baf2746081402d82d323ea4cd251ac2c309ed1e16138826b04620d42071c0e30412141c6488785088e03146088cd7007245bc0f18cd10eb61284395919d1af51e160db81a50a0e1e146c94711835a06dc0d981a51a15038e07186d9034a07ac8d881650e221b9c2bd92b9146a3294108820b18dd28d64918a0d09b228d46ae40e3996206dc36c81a503d646c41138cb701c60a6a65bc1a5036e141c9974cb18e2207ac36c86e703da158c65b82230ae6198495c8cb126a532de2b187110aed32c60f581a509ae06b42818a3d091e061448881b7036606940d692c0947b2f0c1de8d428e23154465b430b808604620f5c1eb0e220c2c9a88a3d18ca32ec31e8cb108f22f0c0198dc31b46177c66b92ce996307ac3888c65197618f46584cb789ae149c65b4cbb83d608843888c6509ae47ec5918cb78aa64ad2185cc6503d6135c65b81eb0732520431e865718ca0c2a65bc711093531465ea868b179d277e2b1857693bb141428389dd13bd28f66328c908e23158c2a8865724d919661f38d3283d707ac32c8c9083d707ac6328cb71a8615341058c1a83d707ac0ea8483091e11dc0b28cb718a2368c6ae8055007a0e2c0768a3d1af612841f88cd120be3044044816f0e2128f60b28d5d097e082c51a822517860efc6c983f7182207c46de4a358a0a140c2838a35073e28f2484c16f121126665fb918517a1196632c81ea8e2b0b0415d45e589b22662127c5950d5a09942df41eb83d6093c38a854f09ae319495a852f0bc932c626b92b50bb2370c6a18ced192117960db81a50bca036a650c039259d1c561278507088e23cc9c592d51b3a34e46428cb1041e152460d424f8e2a07ac1fb824f18ca2dd65e183bf1b251c5638a81ea8617135c24a933718a230440b7830a8e2b0fdc0db81a501c24e2a127c16518ca35720f5c5050a0e1c540f584a71ad507ae38a81eb049e2dd40b28c3d090a3572633d4a3171f002c56e4b758a0a141c2538d2c849f1c542828507049e1a2c2538d64849f093c2a581450f321fdc1ca871509ae2d945ba8c6509212dd62828507266e129c6714b658a964cf238ac24f03d61fd45ba8b6518ca0e1c26b92b50bb21c542ad8cbb1956010494147158a96075438a81451a9a181c40887510b06161469984a119911c562a5871496cb07ac12787f5070e075426b8cc11b9e354c2ad8b8f028a1e5463292b50bb22d92632c50522c52dd6282916303d6093c3fa838703aa135c95a85d91b7a2e3c3458cc11aa6156c0a2879516cb1d442c1858519b11fd63fa8c5b090a36f23fac38703aa1b6437084d70d66141428185070a8e2d94242846b18c230a4625868b0ab6177c3fa949516e11fd662584bf188212843fa8c2a96cb1b6437084d70d66370c1c385030a0e1a2c65b8c510ab611e46d185df16ca525495e84a119a21fd63fa858523312d9628285030a0e2dc45ba8b65257a10bc1f48d9296db0e7c5b6424f83d632746328c99184a150c96d81d71942093c64092e107121d4440885ff0c7a141425d8c90849f327464c868b25b6150c2508c67049e482463e424f9942075c12741eb83d632746328c990a86075c3458ca125ae33c464084a118ce482463e824f870e156c8cc824f17c133c664e92d703ae32649708cf0a5af177c2f092d719154b8628285070ab2156c1d88c7c99e30e246508c9d0a861d4440888249943160c2c28c810942319a0f5c1eb0a8e152c6e741eb83d6373c6508255185e354c2358dc29943042c26b8505194107ae08584d70a0a07ac2248ca1a2c612520f5c03d19e232cc65d93371942178441288170eba09540f54cf18216135c2828cf10936458e32f84ba99e3082c01e81e90eb21d5c3fb87fd19e21a2c6d5846b1b7933c6303851f0bc233c412a85ac99e314142818cf1237236aa12fc25f03ca1d643ab87f70ffa181c28f9162a5b717642ef934f19154b5e99b8c6aa5ab06dc0d2850701c623cc5db52c78bc2209205bd183007e02da960cd0b178604e46284cfb99f633ba652c60b194a085c632520fa6ca30926c1c39f160533b62a4920f02890c2e6e18c9119da152c01e80eb0bc20c2a66bcc1104a632425f4c65f06091fd63fa8be90942335c64c824f18cd2fa66c1826125811fd660c8be11812092c25f8be88bcf179c3fa52c1990212fc64552bd9af612fc6d149838d16260a95bc25b0bad048e0918f80a56b126c9a78490a547177c2f08d3d266e338236dc4c70db54a6e2d885b70c554a6621b8e5aa51b03b422952838a921a2c38a880a8c6318c409484b0a4ff26ec26e8b08a4f318b4330527783ba195c113478d89ba1e3243bc457096120ee41d8863051a21da93ac4f102aa456292cc54f0b7d01960329388a4ab255c0c25235839e13d40a88184a38f025c2cf82388fa3030c015478d8296471c3c687d0a447017420941f184a6032c01981f1132518c6257917d0c620aea034c5330ac61584034802aa4432a945758ad50f162bb24e7c9ad1386273c3c589d0a43b4fa420c450d8cc613643f887e10a191d0e3a18604a1fb167429f460b8ac643f22b2c565286d006600c860a966f006459b4a4b8032292a45ec019117917ae00c85eaa42b0064a554c89803232220aec01902b9054600c81508c570064315520d8032495208fc019023d055e00c8156a3ab) (ReplayFast.packedGroup 6 0x149c2bb41658ab61d4206ec5db01ba2f0c05b805108fa03745d584f917aa152c22980b700a2141425d84690c7a2ef42ef8605102e1d7410b8cee81bb13e422980b700a21414019821b0bb607ac23e8469097618f40b280dd0a964b3495185df077a355a2edc0b700a211fc0f544f999222e6405b805108fa31dc0b283bd18f9128605b848100a1114e0f58c6508a507ae0f5816504962dd46ae414b82962c62229cba5016e0144388847d19f205941de8cfc870718f45ee860483d705940f542bf8b8e213a156c5050a0e360c57e425f870a0e1c696424f816e0fe4028424b816e0fd402841eb947a35720dbc555049d06ce05b805108fe12246a141ad85820ae2088c6570609038e0088b1081bb2f546a983bd1ad502de26b81b7034a06b4281850701c602dc2428111049606cc1f883f7030a0374156825f03d623cc6b78c01097e242212fc2ad09ae06b407180b7090a06940d9818507ee0fc4125811102ca2ebc5d98b8d04be2eda156c0e3016e12140d983f707e2092c62085db188d07ae26b81ad01c602dc24281a5036606141fb83f1049605940f5813919fa340c5f78d0704bf05bc4ec41b38222038c05b848503d606cc156825f179d0ab612581eb01c602dc2418485022206cc15f85df055a141425d863d0bba17fc40a872b08a60e0c62084a107d230ac5ed87eb188d114e12585df01c6141408884bb0c7a2ecc2508b9d180a2e321c1c1eb0272340c25083e919862fbc3f58d06857f345c6688c60855b06cc08880e3016e121424181eb18a2097c3458d170272318212fcc5b0272344a0d9c0e3016e120c36c86e109ae1acc0d28485035a140c0d9424b81c602dc24281eb022211ac241816509ae1b8436c85050a0e355c6258d09177a04e4125825f0d6625e41cf897c84bf038c05b848508d6312c0f58d0902222ef409c81a509ae06dc0d683f7030a302406e8d8b02de033444a424b81c602dc242846b189607ac6848111177a04e40d284d7035a140c33e81b3830a2442088c0e3016e11ac0888c8b0706044607180b7073622bc2358485090605940f581b319fa35ac61e8d57195a00f4088820d23ad06ce05b839b115e13e437681b30222114c15641b3807a07ac37381b305aa038c05b846b090634246d88cb31b56152c106868b03d2097c3a9875b0eb21d5c690875f0e761fdc3fe877d0c0e18245b2824b0bb20b946748ccd26b60c4407382be8ddb13e401e80e3016e0e6c457846b090a120c0f584d7034a06b428385a107e20fdc15681851a1236c46598c091ae6362c2a5820d02de022c20581e913b61d6c21e872b014113e607180b7073622bc23584850906312c27c87f488a7177407180b709061b6437084d70b421acc2298cd90b0a48dc60f445381da141c2ef936b104a20443e08add08a6136c5b645dd81c602dc24186d90dc2135c2d086b3090a059428285030a0e12fc5b48b71073e35ac61e85df17ae1f1c412438381c602dc24186d90dc2135c15685a10d66044407180b7090a059426b81a5035a31f40c2920f13b90ab608880b7055a0fc41c18c8102220e0c2ed80b707ee32122edc4bf016e06941fb81b70a06141c07088f089f304441c180b701c612146124383816e0fdc1f880e3090a120c0b28383187a31845ed8c471882152c20584bf01164a248b383d08707135c0d680e3016e12140d2818507ee0fc42418165070605bc9b58d6b1b0e27646ce4383983e2ff42ef854b1cc62f5a156c11101c602dc24284831b9e316c64c936b02de3062102c79f0f824c42088c0e3016e135c0d68485034a06142818144816f038c28280b7090e11bc0888d3d1aa6177c25d863d18ee2fd401c8253259d051693f84df09b226e2088c111016e051496b854901c6141425d863d0c0a20543cd91fd17c105160718487193904462a68c1b042e02dc071848703d6345c2378d090bbe141425d863d19da31ba05bcc1103d6135c6588499266e1dd40888145016e345c66d880917dd02de0a2803f036607ac373933705a6081405b8cf319820b0c15683970a9a3272156c0eb0a0a140c3ca875f01ca1df415682090bb24e6c23340b7a66e038c28285030a92460c3cc87f7164602dc07384670a5e176429386050c7a15e41048c1b18d502de8c187990fee1e7439e8549007e141427c85030a0e02dc0898133026e05bc0b48171097618f430286090bba176c342868b07061bb456687f316cd2c8e8c1879501ca03ac6554145836607ac373933705a608146188c61185a30a42a482c3164605146124b238bc2141428187950f321d7c07287f70efa4da4302820901ce18f4591846682231dd426b8cb10932304465b8111077a2e4a088c1eb22124cdc08880eb077a2e82088ccc919761cd43ca81112306334609c8bd499932e846798139016d32ee0728cbb1957178465593b099770ef45ea4cab8a92460c05b879905ca4b423bac1b303d61b9c26b8cb109324cdc1698c11070e140c2838cf91872354c67081db01d6178465d87751756013c09c81110e6a1cec3868815010a20946a694531a66022c5fa477581d607ac67c8c11040a32ac2ad805505864da43ba9161042207e265dcc39007a31da65bccb7007e00d45c94cb7987200c45d5424b84963082658c0e3194b19549a54c1182ca31f40b28d2d0a9a306c0f580e302ca33f426b81b30a0a))) (q (q (ReplayFast.packedGroup 6 0x160c8c9881f051a1af67a992051e49190673b86bd1cf118fe1298b6c81df2c44077458d994207948b7835723ae190431f875304ee1a04368858d0ea12dc65b6851516812bee5c783d081e31f04395809701ba03c241bc5d517ee16268d092068b0f151c2a58f728633175418c42758d16475a078c51f0afe115425e83e681df2dd4235847d0482088c10493c91ea23c8c78b838700aa156c0778f5707e22dc2077c46b1ec2120c7b485df0a9611f47b28c43188a39cc01c82530a760034967835715f603c407785870b12190431f8275019e20da5bacb111ec52dc67b3854704aa100c739803906ae09cc51c8f2c96232c444794b6d81a22da601c90eb11312d06068808b173e226229bc5d50a6d2c6612a868b25e60792588c241041203144ec8f171ce6094c7b18afb8072120c23e846b1ed23d947b0854b23ae48ac0f384dd0ea61d6c3e0872b01ba2b7257cd00509612b362ea9206958f16543f948998072467216fc2e505be2262520c26104bd28fe2f583a4940b160c5024a3d991212da51dc2390a5a15da51bcfb104164062120c9d9048120968d683e68af3154c30788250af211ac2af84b684834a4400d8161010228dc78b82411ce600e42bd863d1ec6120c2358f6910023d82120c251048209547a38f2d18763d9a51bd291003e05840a780e2932f475c01c8ef0932b3eb4105901483b34c140ec87228f7728f49e4929100b2209402d816100d60e5487c87bb132e26541cf8a36932b05849e490f92522016c3dd806b072a0f241cf87a9147626543f3926e932f265c51f8a41079249949374a438422085c7bc4a3da522007c0b0814f010108d611f8235048928e66758a1f8cf2127a4eec89112460a0c14e842f158d276e076816d006e4bf4052497d9e363f547f0897d1fe5272e9df8a6492af17cc15d43298652272c1c791750dfe255a4ecc9d908624d7a4eccaff08762bf24c3c89112c20b9c21d941a92f3166c1f34735880619b41f34349a42a134a18cc5430d16261c903416182c20202127c01f003608fc7c78239046a14b4a4b8363049d0c561c38978855703b40b78037040a1cd4089427f85860aaa0b0d29126e2154c2bb852d0af603641fb827f02c2195ca3b882682c300742bd801b02c2209a13fc0d9003609c4135823d06c60c542ff416186c251dc38485ff0bb60dfc18c827f069228bc0b0425f8116097a4dcc0e1080602ec8df845f07cd1fbe418922d237114862a18583071212fc2ef87ef0a421eb43e28c6692fb160c07683891efa3a447ff808b006e177c2a183a692f3177c2a1808b006e160c870496fa37e00ac23383e182ba0f8404c495795e22bb45758aa50386372a484cfed02de3a32459ce831f6605bc78847cb870e015429d462589e61aca03ec5532886011445983e9088a10ac061807c878b0e7c31287cb07892096a4c9469104923c6017924c919338fc1de90c68f731ee493748b5818202ec2234607839e181a459d34d27f922be457843b086222cc9a68a36915f290c45a842f269a28e2427c59f03be157c31585728c97322432544638762118c24f48258aa615e240bc54f16c1018e188883080bf018c02f81b89013177c94647f58cde0cf435b47f384ca4a523f5c3611a461b642f990fc876b1b942b48d1f076915962a381e480a301442b247c780a249523bac05124151dce0288b408d37014434d45af80a216ba39bc0511191091e02882468e4f01449c0471180a243b2377c05129211bb602894888dcf0144a1f46e180a2450a2bac0510ae91b66028949e8cb301449c1462380a24e822f9c0510be5181e0289262820b0144082460180a2255a2ffc051227d177602891f88bb701448de450780a2455a282c05122e1140e028916881f3014407c44f980a2452207bc05101ed128602886ee837301440dc414f839e053a1e6d03502de00e42508113001603b481884772072152c1e6902b01a2094c3b944a180721cdc39c87270eb2463c81b83f1204a022c229c253014d0f3601c83f707d20fd481b9025206a098498a43a58c5619821c1cf9f05863df2032c05100ca0ed2127c0510b32482a06ec00b0006028a05bc68b0c0216b2029c039006e3c42028c4a100a602dc02880dd0a0e4f241dd8c3c816f014c02880dd0a0a140c28383bb264635746328ca519fa35ac2a4918316461e6467187f72372355c2ef932480a302dc0288c85079a319410b8d06816f01441d28c8480a3014412780b7183209545f040b7849e0144129825b1931014625083cd0a0a014c05b805108a6311c652803f1b3a15242348d8b0bbe0e0c25d44a189420f32251c5df21c1114e02983cd094232941278453185e02dc02883eb1901114e02984a3185e2f840298a0108a5128e0298c1918b6373c2298a1f2305114e029808b0076141c225c0a3018a111a1e6ccd700a630bc64843a599f6014a156c2e50ef9092e22586230945069602d82232481014e0d282ad0496014a156c1a5055a092c6c942ad834a02dc23e805084bf463c0d9c03925bd06966a180b700a214142408c3908d234f407684bb0c7a03748b58d2d04be06cc6a992a30a06141c63281a518ee0e8c1cf83a503aa152c01e8afb0c0a20443a8870d0afe02141e68658834b03748b58d2d055a141c2828af9085e037403586d9034a0f243d487e712de46c457641eb8a5e) (ReplayFast.packedGroup 6 0x31c1f483ef07e2037423b80f103f2020c067824f04d6272a127c1df0b3e17ac2b940cf87e20fbc1f483cb019e3aec7d690ab214a05bc083c0ed22ed020e1f8848307d24a3c041849f1f62406485a904104de10da041c045090611dc2b785330a5e0fbc1f48553020e057404186188483033c75d8fad215605bc8bb410780ee23cc85340f188ee01141f783f1251e4f24948801b00b215e49b1852d0abe0f9c414824f0cf233ac13580ef93fa27d44fc89fb00fe27c206ecfb7215a42ec7628f0b217a03440b785472455031e00693c9018e0374077848308ee429c1fb909d1f623afc129808b007a03c485890b901da05bc102942681e3022c01e81d50a8e160c5fb87530eb61e7c39594a3014e05bc84a901b215e01542ad844c81df3edc85690a3217600f41fb8a931d8a42f40458bf702de4b9a06ec48907ea42b2063c00d018e12241fd8fb7217a3b14851803d0a8e098421c8bf6818f031c85184832139031e00693c9018e120c23b80dd1f52424484a8eb7007a094c076808b01a2028c102872281bb102c75f82c51f61031e84c8fb701de3b12006c241044a003406380dc81df102c16240dd81ba3d142418f3e81bb121424790b6818f00341208223044a08249e4806b018e03c408380ef07ea0fdc54980dd1eea3ea47888fb31f6a075c2ad84790a423eba06ec0dd1cde05ac7a140dd890a11e485a81d502d63a6475b8ebd01ba3b020b5c58300722fdc14487530eb61d5c3af872b0ffa467440f828d212a481480d41079e76121484e40f187d203be79e84852531033e85483e9213d031e0068241044a082406380cf01de122c1f78f3a81df3d0424290b2819f033c79d8f1107e2512473788371e85033e24284791f62135c84e83f103f23afc41b90b4818f00341208225018e3c442428fb0818f0904104854b0c7e003411280c7090a39ba063c2410412152c31f800d044a3afa006c9d9019e03c400680ef091e1214120822304124f24063913d08f2123c2458583020e440c88589991dc5041e247848b090a3c1401c85470b0609542b287570ffa16b43ad872b0ea61e7c3af8bbf0116097ca5180a7051a1374902903a818f033c078800d01de11e424584850482088c10493c90a96041c0b5803904a6022c06381e90eb61cac225416b8a9605ac0f282551e0505ae78187570ffa1d4c2a5838903aa09542c185ad0d163a7c77d855b0e99041e083854b1dc22c6476f41078a960f2c01c808b03d21d4c3cf93992946441a067c0f1001a03bc23c848f09161214120822304124f241fb8107225e43e477880c78a9600e4129808b03d21d4c3ad879f0e562f3444c80a7018e033c891854b007207a43a987c10ebe094c2ef91d7259e1bcc8158d8d225648143be84bf02d61a0413b8b07089d041e0838f0504a618fc06882c50a2a2264205872322060e4c88542c584a62dc2083c54b0c7e3b747808ef9081612fc08387b30f922bea083ce9d0a961c6c3bd875d240a28d40f287411d5e0944563832a81e303bc23c848b090a4f2407882c5020e43cc1f881f9220a43fc18c9106858b003407880ef08f2122c242824104120b141f483f1225a448c895868b132d0b16162911b223a445434591d700720e0a05bc0b70707152c7748eeb1dca1a2c12a856525964a2205bc54b0072094c0f492cf0eb21d5c2ef87f70ffa445c05b9118858b0fdc8874107870e0034078854b03aa03bc23c848b090a0904111820900c2041c162911b222a35d48128ee70bbe01542ad803904a603442c642c58a960fc40fc81e50ea61d7c51c9037290e481212dc67919d507e611f8f8f143e47aa083c5d504aa15945df87570afe16143fe92072236417404b849f0cf208f2078c0ef08f2123c2429137001a03bc24784850482088c104911f20720fa41f88f0b1e0a44bc89e80d117ee09bc2ea87530eb641840788288801b03bc24784851ffe03bc242848b1ff603bc24284791fe603bc242800d1fc20fa41f88feb1ffa452c18c40f587ee0fc47ee40dd8ab61482006c0ef090a3a4407780f508f2122c2428241044608249e4800d1ff63f541c480dd1fee3dec2c1825b0a861a2c0eb855b103e46643fd85d90bc21d7c7ce877d01f61c5206ec5df1ffa3df42c185432909003607780f508f2122c2428241044608249e483f71ff63f547f98f7d097e01542ad800d0a2a2f443d987af139a1c6c39687c503f2481456e838304e603747c68ac71a3100362ad8055011612fc2ef800d0afe162c7f589cd1f1a102c1e887b30f5e1c6c39687c503f22b741c180dd0fe6346207ac48f090a3ffa077c241044608249e480ef07ea0fdc1f480f51e3a3c4c7868f151cda3c7c1c380550ab6096c0838f2109063c6a083c58303ae1a2c40f85210a8646643fd8f190bb217843af8f0f03f2041c38a40f5a89203d47ad8f5d1ce2151c5fb87590eae1fdc3fe82c51ebe1a2c8cf42c589063d6207ad44901ea0b1473d84831ce90b1629d8547058a161a29dc08b0072079c3a9875b0eae1d7c3cf872b0ffa2264053853b0b06464ca5185ad051a137435e453b9ee60b162418f6c81eb0e24a24854b03ca1d4c3ad87590eae1d7c3cf87c10e561fdc3fe86410072022c5e68899014e031c06786d11ede3d547938c5702d601543be853b058a0b0c3a580f5097e177c944844f07a21a14340840c8da3)) (q (ReplayFast.packedGroup 6 0x3fec0f1875b0e562264062800f01d641c2007c1d5055a003a053c08b006e05bc05387290e561ce43ad8113257e03ac7cf40b7818e05a424180b7035a00dc1448ff91fea3f7c7fb816f02d506b61c18efd1dfe3bec18a8e8e816f031c0b48483016e0e0c12f81ad0ea6204495f8e9525f63a5a0d6c4bf01da1d7c3e08add268a2f5c7518ee31d6217643be83110359097e1c58f091d263c1c76f8e9f0bbe00f42ad8530816f03b41c58045006e097c0f187530eb61d7c39d872b26b6044c0b780b7011622649cf80c5055b012c03d40b7a24243d481382ad016d097e01b825f1fc63f9c7f2816f0b19097e01b80ed0716022c155900320023f5c7bf85df0a86160c1d34169821612542fe825f007a078c3ad873b05860e2c076811302d20f340b791050896446a0b4c03d03c61d6c39d80ed26b604dc08987530f821e7c1c18f011e063b7460592f5097e4ce40b486870d06103422842c3807a078c3ab87fd0ea61d7c0ea828907063bf477d8edb1d36300c603838925ea151c2c1855b240a1df434386830b521d442e282c3058e179a144c03d03c61d5c3fe875b0e561cec3a9875f276a05bc88b9033220244e48ce92050a8e160c5ca425f9fe63a447be8fd50c4a097c28a82888c4b147c144c6251fc23fec3d98bd084bf156c0eb825f1fc2160c7fe425f871618943a740c7891211c41fa847d1de200dc897825f1fc23fbc7bc8fd31fd20e24063425f806e097c07680370fbe152c40785df0ea61d646318ca10ebe43e4156902a84bf449c87b9029225244342a1858304be01542ad821105120a341ab4625806e1cf4396875d276a078c31246419e0a3b9c7808f03062a3a421c1ce8b07063bb42418ee68c4b05bc7fd458d8a86260a227c11100b201ea06ec23f01ba276407ac20907f60fc41fb928f001a4f24227858d07f60fdc241846b0c4a03d4484816f2266203c89246259d1a3bdc4078eee889f0fc41fd83f70b1a120c23585ad0c7a113c7468ef71dde00f4400444f87e20fec1fb844f01eb00dc1fb8625276a029c39c808b0eb2078c07a46258e521cac39c875b0226078c0768fe88b5b154c2b9855f09451636778912b221e3fac01b816f011614ee97381e28947011423584bb096e4f1c229d21300f5113e01b8909021a05bc888902d21f60e24225c08b00aa4e7a208c4bb08223bc40b7912a882310444e74437a42604448ef431996624b744c442df85be0c6459f8ddc86332c74175843112b904467e6831905a903761fd83f107ee020c16c928f279201ac948857b003e015c02c8fcd0c1e0444479814f26da03744858891130e258416d83c7072710bc5934111a52201642bd808305b24a3c7e683f700ae007c03583950102053c9b680cf8792242c3d487e7191a37944914083801a042c9e485530106089494881610036007c00e805700b215e40678393029e4db40888437010608940b0929100ae033c1c9936d003e053c94780590036113c112811105fe0c14135862f0cba214c312844a889f09c4067444d93ba22ba225c22505fe0d449fb826a886f0fec1f885bd22c612542bb852f08ce48b41e2c351261d0e4e9c5808286571a443479134862b1a2c77a40cf810608940408083044a4a4402b816101c2074c41340838106082494780cf152628dc120d3c9252201642bc928f00360584022806b072a11f4235840326c614b42af83e7105219e4675826b14b2297c1e28a60819f4f240418209252201642bc928f003a006c0b0800d0aa60fec1f880cf041203c41208595047a30ec91685770a5e119c195820b1d3240548068315202d0cae7418fad1f4a3ebc18ac0d113b5090618a8e831f5a3eac7c280370816090462643158416404c74c9015200e102c2c58b40848345cc96c40f19f52082c80840cf847e494c8174083819e0fc41f7800d01060c541f483cb1526272c0788fad1d7609040b1803d03f2002c97340f1939629944cf90a909b603c218cc6d50dba1ba43884315862a033c1f783f107d2020c2fe800d02164f242a9946b04d6025c24f859f109e0c649098f8b2752117c8d68495096e22f425d4319819e0fa4006808307de0fc4135849f097a23cc0784315801a020c06783e907de0fc4948801b26c614b41f384bd01e24f242ae8081018a22ba078cfad21523aec85581f902de1a2c3ad87db09cd03760628403250e22ba067c0cf01064a3c006810b279203740788fab1f663eb41fb8a931d0622cc7da803702d7022c2c192d281e300f40fc875b0e5603c40b583f721523aec045816f08a505ae0fc87570ffa1d6c395803d02d642e45498ec304ef022c8c4416b8a96160c12a85ad02d61a2c76040f183f21d5c3fe875b0e561cec3a9875f211a404c84f909b240a0fdc75c8a93214247dc146920681bb033c041928f001a4f2406e80f11f56427c0fc875b0e761cac75c80d123ed07e62a593ac81e3102c1c3810b01e23dd474188b303ae01542ad80370116034405087230e1e1e7c38683a907a203b4075849d097a3ebc8dc8f9081e3152c01e81e90ea630343e08ec11d7e11ac75e85df17ad03768468fa9181a3ada067c083251e00349e483fb08e20fd423e80cf01ba42347d48eb70ed2425a06ed09d216a3afc20583d30f661d747ed8fb0819f405484d8ebb211e42ac18a90a4818f022c2c185430945020e947800d0aa6) (ReplayFast.packedGroup 6 0x3464355856125de05a67e48d291f81007600e825304aa03742a080ab010608fc7678137826e089c147401d81ba095404182531d9e08fc0559253003602442a78595238e00749a3816907ee33ec763416984a63b2c0b494931d9200341dd8ec682d309541298ecf0a9e21549e48561110e0ed42138573003212e4a5740dd8156020c11f827b01ba089c09b93b7047e22b409bc56310aa494c2ca854f0036024c11b853f228a19cc18f40dd81ba02ac11f918724a64eda06ec23f010602ac12a8253230e494c76740ab810621ec436808384a2090c12b8e7f0156150411f8bb90b2a08dc04180dd0cde408a06ec28f047e15c42df4083815615045dc823f24a609f42ca8237012647448e3825701060da412880dd05ca153c2df83430cde13ac68c84c30e2212ec2b186a508323a4c1fe8b2109b6270a06ecac305022d7a055cbb90b2a08fc14a94a524b1020ea2289be803f03ec015401d937e085c108821d1eee0694701400f80ae3ef2006c01f001e007495580dd01064a3c006806b072a2764055894b15e62bc409b83c924ca3792055c2d906da0dbc0558297191a2c3c57f841927c62c12055c85b14cd0166a158a66803b007c00788f32792011403d80590c1e00748c3856f01560374041928f001a05a422382ad10760b64085855313fe100c1b08709015205ac2d78235a42a25e20b5ca3f0a6a166c1ef84670a0a12520b4c0ab088e234207ac4bb0832477a067c5350571031e0a392a7127502de4958927125e1e2c498400f81060b649478553001e08d421b85530ae614cc022800d0216007c11a8077246a4a3c007855f0a5a02ac06e808305b20fa406b890b23be0d9420c82d105aa483425d81a72296026411b831b24c2188c5448a55151e2a5c3788dca8097029c3ad400f8aa615cc2af85590a5a02ac00f820901ba020c16c928f001a4f240078541088e23cc025400f8aa615cc067808305b2157c29980ab003e082406e928f001a4f2402280f5046a01dc063842d07ea0fa406b800f08d612ec20c84b7034e401404c80b701db50340a380ed05ca0a0455040ed850224ea007c5530ae601141b0862306ee14bc29680ed252a18648a5800e81db154c2b9852f01da14cc2978105005625bc04c81a7293103b608585530c321252063d28f003e08d41b085530ae603d431183770106157c29680ab0412037400693c9008a0384251940720be05a420180ed018d05a607080bb275214cc29683ef07ce26e426840eda0be042c201848908e205a407685d502d508ee80284b6846b23cc22385530ae6157c2ac852d0156007c10480dd251e00349e4804a82c30574268404b808a461c03d84a3009644b48158feb2296151c01e823927ea0d5a07ac08305b2154c2b9855f0156007c10480dd251e00349e480450da6457c22388f3230e01ec11d804b1f1e128c8158feb1de2415c01e9422819f020c16c83610a5a02ac279870722be188c22391870e6902ae04182d9015603d426180cf06c21c1ca5281138d3a188a067c0f5008a154c947808305b2033c22780dd111e227414c831881eb02ac2d880cf10760fec1fb801f01060b642a988f30ade17ac31588bd22aa4ae43e9846b230e03d42fd8245062208d2055c0cf003e037404182d9001a042c4ff83f107f6154c022836101564f84a0a85bf0ae614d438492a90a0a16bc330819d00f6125431684d3003a119a067c01f01ba020c16c80cf2556457c0e9837909861a9ca0a40cf87ee007c1fd80dd01064a3c006810b2792154c06781130a6615ca089c3f7029e4a3c00f93c9001a042c04180dd07ee0fec067921305b2154c08885ad0986526420882df24d5033e90993a905b23f3406785b128da044c0b04241834606d4070416185b2154c8ef856f0bd618ac45e870522aa19843e9846b069a17ec1b185cf0be5044e0ef81e111122152067c553019e14e42df40cfa4264ea42a9814f13b2477c1aa860f27c216fc2ca832106520a2200fc0dd01060b6494793c90aa601ac1ca929102c2007c02c857902260204062814f058e090425d8fcd019d0a261228029133d033e14480ce84830b6402293630abe20a440c92b92829044e120811301060b6404082c702c24a440628553251e4f2402c857909763f34144d443051109060898083010203149e48161251e4d8c2ae8cf5115d044e04182d901020b1c0b09291003e053c947804500d60e5412093630abe20a440c82c30cc21bc408942c7a8ee15ea161c08305b24a3c02293630abe20a440c86130f750ab61f780c6848303740b085532522006c51d905b01060b641204289912222bc12fc96105b610ec1c9425ba42a13320d6c05908a503764ec80dc81db042c0b492bf02d61d4c29b8bbf0ebe445487990251dce447c28f80ed0efa36b41728ca082d73c0c606911c82d325f47fe41139216499c49140dd81ba09ac08983ef093e05a4235825a82d303741358113093e0fbc0b4847704b505a6089855301ba09ac427849f01060b640228097251e51ac90693030b3e0fbc138800d0216125422e84cb08be1324514802b0c4617fc1bb8ceb06821eec45e91de82270374138826b047e020c947800d27920114063840302c2082405b847708d6018c007c641001e446c0b780a70eb6205495f8f991fce4b1c7f240a7806e1cec39593b4801f00dc1c4808b014e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12824c1c527288525f654a893527962a724b3c1530e29240648089d492c346fc9b6495d8dca1b7c2fd91d49273167c20249338e1646a2498c2b90e15117622e825a925f247451282dd145524ae0e78600924f149c2df492182e6446a484d1d5085124064c78283136123664c78287135910de21b82d691a30a6440848cba0ae45bc77844638a5e118a2fac0bb0be922ce1128be8864f0c9ca1948af8a6a288a151c01d05450a9600e82a48c4b1be43124835838620d203ec07d0019049e09392468feb1c1c3fa4611803a3452094c1290c2114660f685188ad715ac250419b8cce066a365c6f90d9522b637294ae8aeb163c2ba411f83c2047a054c01d015122ae44e8535119d227620083e7111313a4203487b99f6438a436d3f90d01216e10c8e5a859f0b4ca1a914e851f0a3c0ee82ce909f09ac188823c906f38bc10c8fac862309ac1888270905300e45d14825828e26ec5818b1312a64c84578481f89aa11d41a44819859e0b540f08298902350d4906480fa10e42541de8e329003421471887f3877a424a3efd0ef22160ef473547d38dde12ca3e4caf112a60b7456c47bb9912243a3bdc34104791de600c866080d3157c2b084bb200a12dc22d80688207040c0dc407380e638c2368d19d250a464a078c6bd0da20eec0784769817608f23a7ca1b27a6284a3a6caf115b2051c75589ba8e970bf41a8474182ae1c52079c0f315c11ce642a822f063e0ad47c54735a00a12ca38dc0791f16401408284b68e2b024c11e44c5898a126a387c85304d51c3606c80d703710dbe1b784a08d4b29ac3528a5c8de71bcc4994193865e064a379c92d12723ab448046eb8dc238041098f748dc3082c10c82171c291b467d3820b201d1af6521899480bf017c10146ab904a14fa354ca65028e29dc494460799ea28da1a7c3550c0e0d3a353ce3104323ec2352c335133d141632a81830a091a7e33684a08bbb22241aa420d8436083470c45198a321772343ca5114e22a2c3c58a848a630e24298468582ba133a341c1a70132453a199c9b706662702196c32d136d0c9e193833113691a061b2914f005606e408182d6826304c40dc46778dea469a2acc6590ab119ce4908a2d05ba289a06ec5ff01b90ba60a382ed05d2252a1fec7270be603ec1fe42598066096204ac09502ba0f9a320ca17141e280c50d807f142918ee1828254898b131424b46378abe18ea31ac1c511550a3e14c82d28227471c1ff40ed85320b5a00ec01d282102ce9258966803b007411f80ed0166044c14786338a9e0d84a3b87090ca21dcc2df869d0c4615da089c8cb0d4e209c1b08112816708fc7c7863301da0074147840306c202cca3b463381da15ea089c113119502ce05985da8c63153c2294113822647fa059c0b32885189637d86f3170103b6a0492ab06c2007411f85130af203b4a04823f03a608949ed8f8e81db08fc00e940906c24aac2bc851301da0cec8a640eda812393c11f801d06a60d8495585790a26074c7c78a93280e0c4406d822310ce03b230ccaaf15b62bfc3c58b048bcf154434c871085bf0c8c33982de8b5b154437686188b3b158c370458d9bc21bac76e45798a9e130ca0a86a70d3a1c422acc0bb236914de5be84df09b2278a295c6e50dae1982269c5990b9d132e3398677117913269b9850689571584a4c44a98ef2327a251c673064511c6711904b077a413a22fc9c90211114e3b985be88071674201444b8aaa32542df44378b6e16c414c44118a7214ac2df4131803604c2206d18d14d1100e18b8236836b0f7421341a3834606d406d43fda4ea19ea1efc21d042238621e6c05f03fd0ed636e831305ad0ae634f82b8874f012401543938e0a1b621c5d1a50c610e0e2c886730a7d0dbe59a86350a7d0da64a9832985ca2b6218dcadf05ca256218cc8d911360b7446a4315895212ea16fc6770a7d05a60b48e66858747946f042b98d521282156c4f308090a6631b86330a7d0a5e90a815d09a50a562cd84a0827b04f49ea42898b2a14fa098c02302610a06358835484fb0fdc06f427b8d3a1a9c25040ab815609ec71c83bb1c6d09ee1df83c1217d095e6ea8eb5077a3ada12ac4190975094e7c591bf013109464e493c484874ef49dd416b810616fa0b4c1391ed904de006856d00f9037609881b88157431471e83bd2181020e3158506803b02ac00e81690a9e04dc06e823f010647249a3416981564eda09bc13704ae00741478225047e27fc05580dd01be374c929801b07ee11148f88e88826f02ac00e828f044a380c11f89ff01ba037c929801b07ee11147dc91f12659037643d824304ae39fa055c25104aa094c76780ab003a08fc2a780dd03a647241bf94150cba15ca06ec0ab003a094c128823f10da494c00d828f044a037c6eb83f7088a3b1c8f883bd1d9102ae129825504a23b3c00e82950a9e09444368083847e165411b9253004609ec9a382fd05ee511c1b0870712ae34d200ec083003a03742a080ab047e04dc9db4083847e02ac041801d18e2037442a93b71d0a494c2ca8091012608dc2a7934702d619f4337844507ee03647dc81b91a3209142d7871109761a842558168848b50e48e0416b815608fc00e93b724a602442a78595046e471c04193470cde05ac7dc83fb001a1f4ca23842682d719f47df8e85276e0e541dd83ff1f76) (ReplayFast.packedGroup 6 0xa3436592ad155928b606689ea945745bc7694a27851a2ab2512c4ab28d2130a511c4f50b35285e1a28a1704cd287e46e88e31152064c46b4a1783a213d44c14a0f828a238a109c21304163822300c4bb096e225c4e4846f0cf601248df8600940f153c149857293fb05c40b98e7293f71a5c35087109047208c24d49dd9322286c5108d491421276e090944e914f229c5c149cb838614424dccef301963972322c6fb0c89260e0c391ed0e2925f61fc80de871f197c40b939081e70e3c079917492e31a3c8eb47d181821f424a3c5c50b86281a4a2c0992009249e9f884ce92370fb498f42bf961e26f443c8b1715ca21d415f48f9937a2c5c1978ae491eb496c47a853e82971c0c0a546b5a2aa1ad207dc0fb0e4d23268c58ebe825b032c72540c3825a030a462ce4901963b4a459c621267d030e06188f88d0706bc34148ab828e2bc41758952914306fc45048958396070c44a48a789ba2de22f2c4df0bc91f4e255853f19121f4a436c26b0452214650d8a2113221e24508484d9192430a10ec217043a3822418c01b109d1dd671a8213203916262a3858903cd07ce0f992c48dd74f94253405f8a32017a173d3e905cd03fe07f82ba8dc3123c6cf46a78ac210aa304c1df0ee907fe0ff85688c07128431185ce8b8f171c41a42158d4e085410e86a68ad31bac3708dfa8a2f154c8fd43b385320b52173c41907620ecc2b482d485c3125c24d84e923710b4614c82d085b7154c4ef412b825647ba106c6090a2e180a0f9c1f312960b6c4a341f385ce0b8456a40738af600744f9801d125201cc10681f305c235dc29587090db2296210ac2171c19083610a88310419085670682151efa20c62a889de8f8f171453a47918aa62d823c6d1d508451b6e2e28aba8d0314d4493405180a20eda336c4f3080d029e0b780a68c03056c01545f993762c24578878d162501468e78050885f19b4486430b8c5e1a02171d21509a10af60828af8853b0d9407f91e88527148c9084283828e0b8c0a38a0f05ca245a0bec2bd28721c9a081c91b053a2514141897081ff03fc08140f18ada01f412f83610526010c2b680f101024c74945939b2656035c06c842f0c020c2c0be817b02a60dfc36a8709060621b49a19341106217e476b42938ada01f4149429d853a497a262c01d13e50a8e3b882a2852715ec040829328ee097a149c57b0cbe0a4a176ca1113ba286a149c2d90af615b400e80f1085a01ac262836125164e6c4ca865705da126ca3483f909e6046c6db897d052622dca1746bd92b2240c3c48948898b15ec17f83650ada45f49cd82ed8cae131446789830bb5097e12f885085c70bb41714659885a01ac2dfca65114e24a22cdc3450311131e2aa87730d2e16fa217c30b0a8206043e3433786fe1c242bd41f394ba24a417389f281e304dc04080f1058e0cdc078808103e64db405d89b9080e02a49b78361085e0f9c26385db0af510be2cb859b0bb6525a19bc0f101020b1c07881f326da02ec0e993a906c2276c98e939b0af6180432b879084bf0cdc14e8287154903c612f82e905b203c40409213034a1af44e5425f803a03c412f88b3139d097e07890a7060a020490981f305fe0d94328865d052a097c217928b113910be1ee88ab104d097e0f9857b04be020432a928b250e27ec12093a92426514c2d786590db5097e07890a703e6164c2a7884d0af618ac17f808124260d942a7928b27364a1c4fd85770bb6514c2b1842e81e304dc12f89fd13b60204909856d13b202fc2148923034a231421d8c8d01e221423e3c361061607443e391e6942b16f41358271068233aa4fec25f010227642b6934d0dca1b5ca21857b0aa219824fdc54f250e2d849a649e384d6209a4dcc26b0b3e36da34fc7070d3d097e04089b904bd26b6a1c86ec852b165c14a47c782f61f1a21ac8b1143a110450d425f860a0bfc31781f301024c74945939b132a4ea4909825f0ada10d49a680a9250e22ae0d289ac886b22cc17f856d22fa01f4182939b2516195c3c888aa885f460416b4291852225dc217898484bf0d9421a41f383e6276c12f49dd9442064c4c849db810215ec32f82c693ab1094686842293730d8490993a903a64dfc4ec444d8d5a472212fc1f30ada0204459807d2426524c226825f137215dc2b181110d7a4b1212fd2130802153c2bb85630222097a226c01d089a273e7d68c2f21051136a4980c508024a1c22649cd839e32e232cd39b0cb20202344c14103921a2219bcaf305062aba12fc89104be0cda32cd1f50cb20c2a4e5cfcd258910d69a8843505ad271e99192ed0b9a347a174c2e9122e284c175814693870cfc3b441f3826e100404092130af615b4a3493a90482153c0f981d326da51dc05d8657263a4e6c2bb86010a5e233a0f9c0810ada524c00e80c513864a1c226902b21c63fac778910f03e618424e1c54f13bd26fe2de83509257141c13d8854886b010c4959354866f323449784350ce50cc619b833115ed26e62a78400936b03ec4e349b18e124aba142c285143a22c41468a02850b26c4142829f155d26c646f8287118d26b642782d693330c4415e42e385c6251a4cbc3650c5e1dca35bc7050d6d263e8668ef302da3d92480cf0102da3daa46cc90111b20a744c749958a5a14942bb49898dbe11ac1cc84d10bf6475424f498790a6)) (q (ReplayFast.packedGroup 6 0x1d2c0e793b302861c3c2ed476381be15ac11082d90602494406f842d0a261d8c412834115d209ac11e802313324ac416b85730daa1b74912482592160d441888bb105ae186c4124763a76602ec4e642a3a65209cc1518762904b051c9ef8824952f07040de894a833706f40cd4327864e4f7a549ca3b21a129c62ab806886e329c454b837114f9276e20191910941275e0e481cd129525ce5a48ac316b62c944b98b5713ae02e41af86ff13b52686910861927a6512a4cec01d133a26820a2c1451345106e00e841a83ef09cc02a81f6951f051c5328a59116624a2544c4f3055a25e651789790d6529fe49a8a9515364f7453f49cd939a4912109c2131c2d016600e8058950b4db405d8db694ef151c9008bf694db0fdc138470f81761c3a4d3c3c120cd26764ce89a6864f1884536431d86620c741934a738b9e24aa4fec6550af527be1fc885522aa1ada4e2ca6514be4fec52e46a5888a0ec2198c3310d49131e36e86d3098d26e652f8a6114b21e2c52349a5965e271426e8b2a93472acc58b828b15ed255e1b093bd0799033e18880cf109d0d361aa834d09e619bca3a492f87ee09aa493c9a3134922860de88a091872a5454d8935252629ca22dc02308b61cd21c5d17d07150cce49388c286630cc41994927803a3f1454d42b7856e255a1c2c385070e436241bcebf1f624104068916e903f13ec27f850116c5087610e88368fd747741a84715928a51a22b5c3f700d1159e73080cb1ded0c3e0e280d4840308042b391cf0ad504c60a4830e812308f438a809102611d5673280cb1e0119ce4fe89b88bcb242c339892f143a17946d945b38b66020a34fc3f907da133a290c1cb1b65146e3aa892688ab1a0c7e643d586c21a7a002c599280d0006019802f006a3a1c03591411d1a123c74b84791d1e177c00183e91d16122c74984bf08aa1f14000800507ee3a54290851b0f5e0f5200fc1e1003d0a260ef8288849f15441274633a55618ca0cdc2e503351ce690a881e86431ce4190425380f2094a351c7090fd5143627e850c8bcf1a8c2f349a595322a4426e89a485670acc0fe8b3693d3019c11349e5a4d21fd49a348a7914e27a44f784d913c9295634183b2928b069c0d7894494a328d40b981711cdd290e00e888e825b04b476a422b81124b248f1822a8a7700e429d415182a2061a51dca6b133e137c5324a39822e045401548a7914e137c26d8b7e931f164c92c40298052263a51bc01d153e299a51acf3520fa05bc75949fd81a603446f149d3818e50341469420912b16544e9926881ff1654934940701fe274a196c1c911290c9e1938ae1065a2972389c94b0e262bb2285c92914ca142c52c4927a1ba1df481048f991f2051a490c6f90bad23e655282eb127523664db82eb120521ee9e08af28f1b109c21285cd076d1b2e1458aaa88270fec034405b80b6104a344c7d123aa109a30bc617006e00f474646179e2e00e4739402993fa00a2034c0690c03089407845ff88de48ca28ec17f02f617fa253c015280511c63e8842884f7015413d443f9de63fb48b7905887fb185c21f843b11b90ed61628f5e856f0d8c15b43a7a18214a47df436f90f63faa0dac02b0fa206d20d4c1d11d51030e0d489bc80d301a406f836f0b7a01a40d185b507f20fb41d3865f0a9e49440618265088a197423893eb144a194411f84a7250e176c1da82f91b1e19021dac2ff076a0b5c1fe8350894f197432b865f0a9e030c06282090ade173c2538017004e218c2c688cd290614742a5816f02c627ac08c8f2e8a3b163428e88cc894f129c29f44718ac2505c8ae87d307610e9e0349251034609942a780c3117615cc29785610abe523c1d384710c021c42238c3750e150e9e2b0857b041203149f5858d052623342a589eb08e10dbe2de83a700d20dbc9de83f9088a4aec328865d00d2068c3b983910cbe0b6436588d90206248c5ac858d109a05cc0b691050d120ef487446cb8cba195c32f88550ade22f42e784a78dde12421d3c36f00d2194432e865f10aa153c0d192510ee61114253915d0fa50dbe2a780c300d2144c2b9879307f214bc2b0855f07da068c928948f10aa031411f83a70976180425b836f139211bc3858049237e062a1d3d3eb0b1a21341d3872b0eb62bd491c88cc874f226449080a4871f389c83283bd20d109ee1398356835326ac14589b680d30e9c1c780ab074e153c034823f0b420b6428985730f2614bc2b0855f146a09ec474833906ea0d14388867b09d20ffc1ec88f303510e9e1d388e905fa0a121d3c069047e0b64474834706720d141d343e38976225c49343a7885a16840d442bf92aa226c146893a8353051c15f8a1f051a1b2c5e48aac818708844ef406983520e3c03480ab85fa23a2034c1a90a9e15cc2b093910abe144c3c9838f044220ec03484bb04ce0ffc04b8ceb163e0f9c06183e3139211bc1d340698352153c2b98561272216f441d80ab0abe14bc2d082d907e613d42408e7d0f1a099c02481af11e601a411788f8946b013451a83bb07822eb21c7c38f0af528d60268d551769119e248882308cd06a622383ed035215ec40b92870cba10ac0d0837f053506a61f685b50b7a111c1fc854f04ce23a417e82f70ae61e4c2978561052610ac0d481a101220dfc11e86d3063e46948a8849891f3051c50f88f90c4a) (ReplayFast.packedGroup 6 0x111404f826b01260034202822904e208fc15684f509d20364216806b06a20d848d8870d0de2046c06281470356066c063940d06360da417285c510d62b5c4d98ad3017203a20d5c6bd12a5066e0a3925d155a2c2456c8afd13762b8c05c819a81ff03c4111822501fe007425d84190cb1055e44788c30e96106c37f8fcf161903fe04f914b02ae1114006842d11762ba428980f10446089403580ff0aa21c640d59295046e4f3a0d5c0d901ae03c403b807900d64f3c8d886d5085a16fc20c829d05aa25bc34183eb092103fe222878f02ae060c04f800d01b2035c45d8ae901e2088c03b8079044a082406285730abe06ac33e8e4f0572179c07f8405111e471c20c829d12de12420d5c0f1044a088c222800d013e060c0ab81ab085a144c03581d9252a08de43385be83b303c4112807900ee088c222800d01ae10b403581d90b7d050e0a182370a5228aa11bcfd505463df20ecc8bb15d2144c20c88d114aa0f841f581d883570824062870b0e22100c9e78159a16a3ec48428ebf208215144f54157888a00340788225041200742a093cf06e103fe85a8fb1210a3afc2a28a7713d6160c82091c72139027e06c8ae90a2603c4111822507f2027c92c8e4f02ae08dc8e883430af203fc07a801d279d03fe8e884bb083203fa0abc0f1044a144c04f92591c9e130c2af83ed07f2153c22293c901b210b445d822300ee01e452a81ab003a15e4447815101ea12ec1f18945064e12dc8d2831c81eb42cc83d8ebf02e6267204fc09f0b7a0fb41fc80f101ae153c2d084452792003406c842d1176144c111807700f208940ab8a5502b2119c07a8a172362031ca0686f10b8a175c40687e9028e0ca448189cb12a50ca672f832888cf22ec57481d9128a28920acc3e102b200aa0abc5bd07f203c406b854f088a003406c851300f2089413289830a82119c07ac09f01e2088c11280f4813f16f411f84c30abe0fb41fc80f101ae153c22293c9001a036445d8ae90a260894104815704ca150438585dd06e212ec04f8c6d0e221c6c0ad867a813f14a404f45dd87c60dc228dcfb30a52421a233c18309f2516a04fc0c5210e41e48408eb5011605cc04f4157847e0fb4222800d117603c403c82250412055c4a284bb06e342140aec5291f61055e07888bb088a4f241f684c30abe06ac2de823f0f2600345748513044601dc03c822504120314386815d02ae19ec6cb870b06ce0dc4233850b8a520e8484544679f523e141518f74874314a42a5903d13d63ad20d8d085185e3ec20d5c1ab0362060c128825286e34de490b42a38ab60154151434d8dc60c5c2fb8bf10121027e01c915b013d07de2ad81f68213009c08485f31179076690b846681d305240e1835b0dea1e2426f832f120a476441585e9074200dc07481d88697153c04184c285f715843a341878072079a0a1d04b19f63e3205ec0df00ca02dc328865d0ee615c42b7856b24b202a4495406581be0194138842d0286073c05b82fb017a042c16c93bd003a061c26b850a8287019405b92ab017a038c9ce865f04e2037c198844523e23b347e190d31c7e07c442683e92191019605b82fb017a0d340e790f102f615bc32f86510cba494406f806528d210b41b8834b067e050a1b8c9db1f1e26e21a6c0b7255602f40fa834d01be4ef4222856f0ca21974135870f130e502c0a140b781be02f45748513016e15ac1fc83ed07ee15e42619259277a13ac2b091c9060217fc8be8466816f22ec2ac80bd0f76144c222820905b207d4071823923e23e3c05b939d0e6e031418083310bfe3b3482290d321aa3f0c2a189ea816f02f428987bb03ea08e47c7844501c647c492893bd0f1e22ec21682210216082416c851b05ee0dd42ee80b70fa612c443b855308ea490a05bc0b70d0e29bc7c086fb06e1177622280e323e207d424084850ec61da228dc3010bba0b042ff9355008e146a3ddc513088a0884104827104d620940fa87bb116736dc180482593864eca3ddc2c124a208fc28988bb03ea038c42791f105ae17fc14c85530a37294c2c693eb17ee14a428d476f93ae254c0e38af08ab349449de81cf0ab24eca3b4ca8906a517e624084850809090e1a28270817b02f43b492ab0ade15c432f86510cba037c121876f0bf227bc22945f9885a215416c86b5003a0cc43dd849b092e13a426b84490bf2387c52e47bb87ea2a4a3b7c56b04e11da605e876901be15ac2899259239201623b4c0bd01be090c00e844504e20b649ce87690e6f0bdc39b476985b20cc44e24737828e29944948a59147622ca264c4c913522402264cf491d9a05bc86843718dfe2a6a05ec2d909920dc40e992ab05ee0dd43b7833d01be494406d842d088a15e445d85130e6e02ec05e878f145e3e3c8f883e70f7625942028553121e1da23b7c371255613242bc837105ee4aac0e984c905b2037c9de925101b610b42228513017602f4a0391f11f1e1dbc3ddc4d7151d1dbe95582f71f1e1e3c28988bb06ea45641a987630936154c3b4c7d313711d8e28988bb09762c7c1f384050aa61eea1b8c4c900b10c9e485801d06e229fc9e9832712e51d2e00e8a7d0ede2a52264c0df0ad609ac26492ab03160ce428987688993037c2b5946b088a4ef43b1856f0ae2194432e870f028613cc264470f84d60c441178ba70b9e261a0a1c26b24a2))) (q (q (ReplayFast.packedGroup 6 0x2d72093c5a1085a04069d780f78b8a170c063c445127d01fe2168085275e01fc2e2893c810b10b45a88445168e12941cf86bf16b901fe22280f480a7009406c80d701e20244111822500a60d943bf8bf1048e01fc32d8997117a0ac4222817c80ff03c41118225083202445f8877f004a15c42b7807700f20fe41f6829708aa46e414485ef0921014e02680f101224aac3e4404d804a111407882250446024400e8209018a4f24026865500a63ec432a856f0412421432a80c51afe1d6c3958ebf0306226430491b32139014e7d89041020214542a68eb5201e41fc04481f6809b00949e480f1044a088c00e8209018a0134029808500fe3a0c7ba8fa91f4e3e1401d80c680ff01fc08088291d49014e06280f10412014c07b807f02020e84821410193d63ad474c8eb70082156c13d40f781b2035c0788c6d1eea3e1407b827310c63e2a029c50b1d063dd47d48f8500a6031e982855b00aa0dac994407f8a961534845404d80fe0c94078804d03be00949e48225044602442b7857101b2035c21692ab00ee01e406280590202031c11980970b9e1014041810989ea027a080cbeb18da34449818a4119fd031e015830b2556041406389a080ff01340788091255601fa026c0f1044a0074080804d185e31b2080c0f1044a02442b78571004a0fe42ca828903be0364955807700f2040413285bd02a21d04084930f03ea03cc51a80c2820302a40b540ff9d42171455b40f594ea3a8436d40e995aa2b6c06ec28b154101fe1388058804b024407882250446484c7e680252792183c06e886310de21cc434807f10e1037607882250446024401293c901ba03d4909860f04824ea42b892ab0ade08240a780ff07fe13cc080828919ba4d1c11f80e902130e0c19040e981e603a2080c0f10446024401293a90482484c9e4860f044a037407a814f01fe0ffc2798571255615bc12985f5048a04044da82df078a0162080c64f0cb612042348773021103fe2b8856f0b260fcc45e91ad0d56008c0fa8493093246cc32d86ee81eb4aac104814f080219b4444849f04d63e3c1aa833101d327641d340e18b3208cc4c340dd848215bc326865301ba17ac14a87730801037632a92131f9a4aac04940c78c5a08ea012c0bf01e202442b892ab00ee01e412080e1039e00940118027018e03748ea91cd08c20ad400f849909e60f1405440dd812200949a68129110d031e01385710c9a194c0638d1f0dda0a5445e40c7804e18348ea409f84d609c41178350804b024407882250446484c7e692ab00ee01e403580250056077c04f826b1f1e217442b884110be216409082dd116d027e078807900ee009401580bf01c2073c04882250446484c7e692ab0b42027c1ec80e9018e037442482dd10fd03a64318881108a1f1c44140dd90aa0c940638893109646aa049c2090125031e1458862813f03c403c8077004a00ac42a81e10a72077c05f80e1039e02449d492ab07fe347c35886df24b20c8c1e2409383be0314049809f018e0374423843b1091037616e8836818f220421d8882813f21f421d887e804b484c07880910ae201dc03c8225004a0f949d283dd036a18ac44383ff09721b5c330847309650246078807700f22ba445d809101ea027c01180c7036a0f748e08400818f4f2404880f100f222ec04f802312c203d41128209018e03a41b740c7a792027c05d809101c2073c90980f100f222ec011896101ea088c112820900d612ec20c80c7012a225c23480dd047e16f48ef81450a35037600e89d902ad031e25d8419017603840e79213080e100433684d71cfa025c30d826b1f1e223c0ab86f324d64cfc3a5409f812203d445d851301e201dc03c802b01ba12ec802809f018e02fc44e40c78122031c9b6805881eb00342a980bf1ab5037606380f100f20244111822504124ea406e914b0a26031411c815901fe03d4408821f279d03d6062823902b2452c447892526da4dbca3080f481ff0314289823902b2452c45d85230ac2234449280f5818a050a06ec1831176144c2a784c30f2615e492c88d10abe150400e869b111e4aec07a40c7812209049d480f100f206b445d80770056144c1118225018e049c06e80ff04e22a144278341062e1c2c8ef87110e32154c22f8481080d03fe06388bb01e201e403b802b01ba02440d6823f01ce144c111822509861e4c61d85bd013e157c2b0934d0a8212ec006870b23520f9c07490e31fd63bc481590f9221e15343e540e9852249ac44882eb0611037607882250446049c0488079035a01ac135826709861e4c04f83390ac24d3425d91df13b24a62063c09101e201e40d688bb00ee00ac2898209018a08f413584c30f2615849a6809f09762764049409f898602544e484aa812b22ec289854f09863224651409391963faa048c8bb0a2603c403b807901b2111404f80ff04d6024c1f58095012e127c981870d005640148a781010cf20242049c0f1013e03fc1358271088a003406c80d711762ba4289822300ee01e41128405018e12ec0c180e90046024c06e819b030207d20cdc99905a2154446740e98976060c13588bb15d2144c015829d0c6e1e3c6db8931130d031e078809f01fe09ac22293c901b2035c45d851300ee01e4063802b200a03a412886e90e821c32074c1830579031e0788223044a106406b80ff02b6) (ReplayFast.packedGroup 6 0xf40f3875b077e38a4012807d001a08940a889d511d105461f78eb1014e41d2090c00720163e8c105801d0242050e29490668243001c8058fa3041600741fb83e907ea3ac483b906d20ea2fdc2a38583011603643a98a770f3e49f2003ceb1034a38a47d1801d0432032c00390770242419c6bf83c10eb641bc39583ed113241b2090c121000e41dc065806b04fa226a090c00720ee3e8c10c801d0ac60484833811b1e6604e483190730442197c8ff41218a523e8a003c0cb1f46086400e803313261d6c390872b0f36028c00380750242418c4cd907282433e8c01981391e66202c833811b890a41ca08bd22300f9045602e84b9138e01ea084c991066a284a082c59527b50406332832f148903fe42a87050ade15c435a40f78d6603d63358669117903be3cb839681c30b9c6b340d980724bc40c340d78a964b940f440cf9252072453380cf087623ba067ca670876299c31e93cf1252291c2e2835f05b2187c24e81c90df613ec9f386a90fc2112414688b903a60de47278a6b2586143452d8a630676057c4cf83cb0f720f6452f40c7831213244cf409381e201ca048c0f101bd021604880531d4e15ec17c8085003a15ec0e9836109f2046405f812901dd0216078805303a6045404240918122024c034834503ea26546db409381e24de404983450672037c21683f710d9024e0788a6d01bd02460e9833680a7010c0e98093018e0be44ab8091019e045c06381d30e120dfc17c809300a6010c1b093bd24a24dfc06f842d0022042c16c80d7073a0ee44ed8f8f122627c44fc898d13ea48a40de8121105a1eda06bc0c70086494430781d301260be41b093bd26fe1902067c1d3018e1c241bf805306c2004c1358db70ca20382063c57b01270d8402192ab016e024c059c293083d024e955805f86c2179c8e440538086011c1b0806900a64aac05b844d0895014e049804700d20d84181805300860d849de81d324a24dfc00b801523921c1c19e869d02fa017c21b4093808e01a40e987090c660dfa048c65f1b1d02168df80da80ff0a543014079873e2c12029c57524b101364f98a47050e299a012c0f1044a088c0488025001a11149098fcd009a03c404892ab00f215c4012800d088a02fc03b8225242601fc049805280ff003425c88870f1a10a41f89202809b03c403c80910ae200940068445017e01dc11281df2752484c026805308fa195432784b9110e1e3421493a507e2033c4c4405380a6221c21489090c1a14aa029c12908b247540da404d83be1ddc8e380230f1a1a2425c8458804b009405980f101224aac00e8a5c804b021406380b300fe014c026802501b2035c21680f1012215c42b7826b28d609c422280f707d603d41b1831702b608c47c588bd020a03fa07ac26b04524aac57084d7064a3234a5087e10f06492c07a84ef15dd03d61a884f115dd02160788053044602443bf802501ae01dc03c80d9061602141358233117a15bc2b892ab0c5e0d9422280f72872141c0844085816603c404892ab0446089420c8025085a031c03f806b1f9a046c0428de50fca1e9c21680f1255601ac222801d14f6486c53c40c78166013401280f10122088c11280f1255611145a2842d00d62afc07a8cb5169d02ce0598b0f289602ce059807f00a6009406c80d7085a03c404885710ade088c03b8079044a01ac38181010efe2fc41858fcd034e031c9ea87e50fc21e9c3c1801d02860a2c0a8826b04e2047c114809704660c9445e940f069a1354555924b154505462168445149a486c5274143804a01ac0a1842d151a111490d8a8682870244078822504463f340d3877f004a035c03b807901b20c2c5f880530ae215bc1358271023e08a404b8233064a22f4a07834d09aa2c2c9258ae4818f1c0c216806b02860a2c4a08b5d073e031a0a1c42d02850406059807f009a0094216806b088a04040a8896312ee25ec313931882a31c0c16e8b2727c62ca2080c025009a01fc0598445085a01ac1458de50fca1e9c08081511b8e25020a8c2dd1541040649f82dd156d03fe04886290a6a03c4029827104d615bc4278741047a17ec1b186530e1d03de03b8079080a025c514849f1f1608d42328160816702440788223044a106402692ab016651c464640b381e24aac16e8aa10516323203fc04d06da02cc01280f101224aac222842d00d62d1403f80f7169d01fe0c6818f00fd03de02680f101224aac0598223044a03d620c87c8816700940788091255611144ad890b00a610b42b8856f00d633140e681c90dfe03dc4b480f511ea25b42848787003a24b41358271067e08a419280b281eb06340c7896b00ff20fc3d2921a80a7009421680f1012215c4955856f00f201ac2d0807f12b611141f693c900a633140e681c90dfe03dc2eb8969100e1e9c6e3896b09724594144871480ff16840268025085a0244029807f01ea040407f414f84ca4d1a093c705253616c43bc40ff81e24aac64640f580fe013407880912556323401280f101224aac2d08053088a03d4012804d0b42014c03f8445085a0b7407f93ae80ff014c2d0802501e202442b892ab0ade088c03b8079044a01ac3bf84191f9a046c03f8703024e3f3408d842d027a042c5f8841907f20fb414b845523720a242f78498824f4aac2d084191f9a046c03f8703085a049c0a1c4452836)) (q (ReplayFast.packedGroup 6 0xa5625c8614852303cc198832504ce08c498042818cae51ea13fc225026d09f603482708347068c1b088e8834700940d1417182e2267a095c563025509ee012807a84b34ef48ac425599121cd20b8c1711e9639e40b98f6e848f127440440d381a6159a120c0d3118105c6120817102da3c1a120cecf02de435a018c037006200fc6ec4165870e0592004ccbd0012096210fc547043d08e600a845a822b14bc08a4233867a27da0fec1c3114106061c4838482fb0094227412783be1a8a08fc6f50a190456293845c8223158437541098c2651d2063c0c704e10416173917c818f001413340c3820247cc3c440778aa600341f481ac803716dc3888623024d0016012800500361654a0380770316091c06d819f039e0d3c140823901be004c1fb8180816f02f417f407780361654a03801b000a165406d81cf01be0fe411c81f5003a031a00dc005048e16542dd802501be494422283f707f20fb42b5801b05ce45f414787ef0921006e132802501be15ac1fc8005003500861138563040d006e2a0825f0a824ef495d82270ac6081c07184c9018500162ca800524b209bc132823f000a00842ca81df0b4201dc2a0801b01e2024492883f7016e153c2bd89df288618ac222865b0ad204448d48a0d0bca04140848a20820b41e42948fa4816f001400d802100ee03c42d0854f13be15a4176401b80ee165412880b7047a006c011802503464944113854f0ac650b422282070cb605f404640b780ee094401283630b2a077c113854f0ac650b42228383260216ba03bc265004201a41f883f701be024492b848500ee4aac08a9493016d01de03483f707e20084132848500ee1b4c36f91c31a3e02de4ec8029018501de5388069000a16541fb80df012201dc0108265090a01ac92b93a907e20b640ef80b7063e0c8408f8b370416276401489c1120626cc9e889ba816f024412081df047a008c4b082530e1604bc25040058b7a00940024095a28a14fc0fe82ba800b49a433791c70b2a4744137824703be025438286b70a9e16bc327862314e611141198004812b037c12a824704de49a43fa91d100420fdc082819f097615e4261857b012a158405b846f14862674528880e84ab49a4123826f0fea474412a899b0cbe02f431d4255a38e16540ef854f053249a433782390036501c8e882550a5e2ba41588a73231a11143c642558a9e077c8e082890726158c12a426f804a25f2129cc890c5612ea128c02501bd00862ca89670042099401294072765091e01282470d421a5c2ca81df0b7a474431180190319091e12381b70a8215542ca81df268e08fc06f9251034611141fb8a070c56194c07c86550ade158c09083b303e60dc2123c55504a2091c9a342518cae1a5c35081a30c46130a123c56b01bd09162c785ce847707d400f423784e21dec135420b8b9a48fa08bc11704163c8400e85291e9d08d68aa850284173c8410c820a845f00741048528822f3c8408b83e91ebe0fd47b883f71ee639ec1178587043d045e7b4811701be0ff20b5d2d922e605aa119c421158e1ddc4ae801b194d08be08b8df90aa6082410789df1e51087e0458bf7140a160c13080d909ba29da105c1171bf107de10480f0822f3c840788223022e07dc7a7411784163da4012800d022e10241048223044a3c847948f45003a08bc7b98587043e0792117c3f1076a39ea10fc7570ffa1d4c072801d1e4216842a385d504de464c2d48f311ebe147c2bf83dd238e33ac427830704fe001a105c02504163d3c1fb800d022e0fa473d8f73081208247af83d31e42358c3d9421b85e223a2105c0f11e42088c0fbcf290c221d6c3cd854d275639ea0f6c3ab0c29078e33184d90ced078632a85ac83b3401451e41cd8a6e279a0d6d4310d4e15ca005c00b18f106ae32b83008337494416b418f80761ec20c6c55513f5060e2a79415030615ca058ca5f1172296453380b114c1001621180050849060e32d864f0c610196032830483035164639416b8072092498240cf828e29940678a6082c31c2417c8da682a3177c30241218ac615a203ecf8900fa4024090904702a2057e11082da82a340fc0a88f2b004a387409c821b00fa40242b18121208e154c01e80c50ae618f400e81e30eb61d64390878100ea0bcc02782c125f241320a8c121208e12148294121824241441e081508243048482683bd02a3009470e412180fa3354804407d804a07b470e81510242415403e904720a60ef4826815b8ac205662a8930c82a338740a885510cae15cc2b0904d077a05620a8cccb017a05420acc07d208d05465059052824340fc062811b0eb61c848049053184e3cac0358485208e0ef48268227058e205c4f1411b8a9600cc10d81e880fb120c829400780fa38a4090906f134e046c003407d800e0484012804300fa419c2a9848502870034456927b1076010c253847080fb001c0128043024241bc1dd927b20d5001e003900b1f460074105814300fa3ccc0a88157804a317a0a8c00720163e8c105801d024241bc71480d302a241b475888990e561d6c95f4151800e402c7d1820b003a3ac41f8907717ee05443ad407d9f460484837906b0776419c03e854720ee055c1df8e2882af001c8058fa304160484837800d07e2102475882c520d901f67d1812120de41ac00e80072016082c1dd90671e66) (ReplayFast.packedGroup 6 0x12c28084fd00e22fcc01f80d5182e0fb45fd8c0f08da301ca5887c30f8a1eb43cc83cf0a2a0e5a06ac07117e600fc025880b0f2a1f04a588c0708da303a038c04b08ee301ca5887c30f5a01c45fd8bff1b5e0fdc60b407187d22ffa025c04b033203bc03883f5182501c602580d5182e03bc0cc80710f7a0fa45fd40ef80962fcc0fb804b192e01c42a4804b01aa305c60980ef1721098699d8dae83ef066402580d500e20fac60b8bf317f636bc3cf879523062f640258481181d06660258bfe80c71f643cc81f68097035403880631b3206646ca8c8304c20e24622816f00964c5a1c4c68b072634dc2428d908333018c03880d51b3206646c484691b210aa628083a88333066469b82a91ada2eec1f78d94855314041d48c82833300ec63d406380e20e842a18063007631ec1cb81990f321f645c882a91ae20fac6d242a980c601c41d0854303320aa41c483eb08ea30fa1c4c03b0a860e5c3cc87d917221e743ae918f19250aa603883a100c600ec2a183970f3a1d7498b87990fb22e4415483eb19250aa601d8543072e1e743ae9317033231fa031c3a100e20ed403183e907ea0aa4085838885530ed403183e9055211e461f438998fe35f461f8b9107124c5a154c063076a0e8403882a91ae22f043e187d717220fd46be42a987d2018e1da8d31074201c463a80631a762eec154406387d635143458b910fba1f643ed875d0ffe205457a8be516ca346c663806319bd0ed603883a10a8614042c183d30f661e7c396875d0ff60ed463a826111322fdc14f85a8876b0fd428083d30f5e1f645c887c517823694649850107a61ecc3ae931708f2314a1d4c3d325d21eca0bcc50109fe05e21d3c08b0a0213f4a5683a6874303541d08d4b07d2360404580d50742352c038850109fa0f443d787c50fb22f046d4847918b20e9c1fa8dc4874303546dd803b00e2152406a83a11b5234fc5e043a181aa0e842348dc48743035403884fd09f647f43cc87d909c605bc2378c5885530fac6a2421187da2f3469840d584220e8403882a907522fcc06a8c37179a1ebc3e2846f178234ea1d5c025243d0e8615480710a9206641d480d500e22f641d087950f822f042378c0687530aa410880711a8215240cc8c0e8743339c5ef42a981aa08441d0807117f634c461f91fd0f2a1f045e08d7108de35e206ac07101aa0e8410882a8874f13f427d94b285530ea41d38bf317f6153c1fc918318261e543cc879f0fb20f5c1548be70cfa4d1a1d3c4fd09f60e9c69883f9230635f41d58798874f0e9c27e84fb07f22f346278d44875705bc62443a997fe35b469b83a78a920662108c3a100e20fdc1088bfe8743035403883ed17fe0e841f88d368743164c92c867d07260fcc6ca439389fa13ec97b91fc81ab01c406a83f717fe0fc4108cd6d09fa13ec1fd8bcd1b2a1ebc3e287d91782138c6c4816f08f2311206ac06901aa34dc682854f0726082410889df195d0e4e11f8529190506665e687ab2755035606a806900e2066467b823f07da34c45e683a10f65066606a8069047e01c42a4803b07da0e5c3ca879f179a340401d854907da0e5c3ca879d0f3e1d745e6839318fd035611f8bf301aa164c2ca899517f62f9c10483d703321eca06acbf3047e035440b8209075103561d38bf300d203520ccc75d1afe2f7a06acbf917da168403086cf0322066436084ff09f6303c1d58b730bae0ef44068b8b0e62009406a88f68757153c27e84fb09720eac4bf857316f2158c17288848757153c6448457096e069c34f43a98a522f7a1d3c1df03ba218c5f3827317c50e863ae8c750727152c0c3c217030d0e263ae87dc855313f427d84e083ef339c641407180e237346cd83f71aa2326c0fb8d85183a2f343cf8795156907de0388dcd07da366a038cc9b03ee0aa46a88071077a35a2038cc1d04c207dc0198501071236141e9947d0f6601c46b1438983ee0aa46a88c1d04c2366c5c38cbf041e14a21c3c01d0432079a154cc1d03ee366c1f481f11b0907de5e98c1d04c2366c28083891aa207dc1f58d8507a630543d941f7871216846cd8405055235a40fb8386871330746cd83e907ea04dc6c28dc90412087a1c3c50109fe069465f80550ab60ea43d1875d17ee30721c2c1f3011a0ba203ec089011601f21c1d47705050dfe05e822686db168415c436b804a02f42bd43699ba605bc70741a38bfa1aea05bc1a3016d006e0d1801a83c3068c0f041838346060a032c1a300c908d60d18234831b068c0c643658346147205ec1a301790d2e0d1834a86c7068c2ac4361834629ca1a7c1a30b6508060d1820081f7068c07d4051834601421a6c1a30c110d0e0d184c68683068c4d6433f8346179a19ec1a30b590cee0d1859c866f068c2bc433183460f32041c1a301050ca60d18772864f068c2d7432183461c9a18ec1a30dcd0c6e0d1937e8617068c3114309834617ca183c1a30bb50c060d1850681f3068c07c42f3834612820dcc1a303710bae26f81c324de46dc0bb407f8346196c03f41bd837a2ac215cc7e10f060ae216bc2f7126d07160e2873285a31c1430981a30c5a12e4330802501790af600a82af059d0ae68ca8b00856b519455242b187b210aa00cc1a30a9e194c326856f0ee6006422942a3843214a214ec409058905ae205816a85330d9c1988325018d)))) (q (q (q (ReplayFast.packedGroup 6 0x4be7e681f281f30fc484e407f803a2b3203ec07d025e15ea03ec02524a21b5c148865f22be1114164807d015201fc7e6822703e501fe70d826a80fb1114148865f01f21574012807d04ae12e41d8407d83221114148865f01f21b7c372807d00fe0094716908103e23e9a03ec03b03220074062807d1402028a03ec4450aba079c269807c83cf111414886df0dca01fa0c8c2c9088a0a4432f819101f21b7c3728025211242f4761854903ce022c03f90a083cf007471a8ec311e21cb43ce81e6859311142ae8244852300940c8852b017a26542ae93b88323009436f86d7032251ec93b836305021b94a3d89ed004a03e436b82c92572172c2c7859722be0a442028473159621343c283548593009436f86d7032251ec93b855d0bd503e62ae86d70dca0094a3c93710aa60b2493b844501f216641fb920285930fdc22286e50dae51e40129371017a19841fa9373090a4ef48ac92ab015215743c285ce84f30e7c13c83c2855f015c21542a9924e44aa14ad0e30a523faa144c35106220d5212ac0430c96095402e8a4a84c74be41134171803a09c40c4817080133dac8598e6522763fec3aa81390a8e0022130cddb01a23942127c03d03f21d6c39d87530f82475c57384dd22fd08ae0658e928423010c90f83650231083e6f08e531c1a399c10f8e6483ef1ce499341ed8ec215920f3d08927563b0a084c1092392031c02c41c580460abc11e41b785960b34113419985ee03c2084c33f0d5e1a643568108832b3ec485990b51d7e087c84e41918aa20c2c2bb41878a32080a01fc03f0389061601f8a3082f300fc9614153807e1c5a09fc03f0e91041e01f87f080e315f4038401f803e0b3a07bc70501ed03be2d885610695039e185928080e3472c02c4063803a23c2030c40d25f1012e019820f03cd00fe27e84fb01de041c4f0850116ce039c0318071007e111447d8b77013a0a7c2948061009605bc611406180e203bc27e84fb020e278401f80630a022d9c22288fb013a2ddc14f852901ce0184611404b80c613f427d850101de2d9c20b807107d613f427d84ff16de012c94b8b2b1abe0ef46da8bc7097218045bc897f05ca343a030c4fd09f6041c07789e1007e05b40b7806300961b24360813f0b420fe40308d25100a1ab43fc869516f504fe27e84fb020e03bc4f0803f02da05bc0388395009617f436486c1055a01845bd92191009018627e84fb020e03bc4f0850116ce018c01f80710076018436786c1088a23ec5bb809d053e175c294826118fd03be274801d01de018c28084fb088a2bf2077c06300e20e5402584ff09f6111c1ec840501de2a2c1a18457099903be0318447107601c41ca83d9080a01a48a980ef166e0824078812081df039c038803f0a5203bc611410781ce018c27d8c8f088a041c1fc813f02aa06140e88842827f041c073806307f2323c22284fd09f62ddc47d82a116aa166c00e8a90820f13d40318c8f088a039c038839509fa1b0427d938f080a105c1ec810711f604fca34917d16f22cac8b6897e827f13f40318c8f088a13ec1ec88fb16ee041c0738189064a058c01f80710076012c2fe80610d9e1b3436481950d8204fc0a98b3b09722de4321881b10421e0c401830d12420a3495b8585045504fe27e8063191e111427d88fb16ee039c0c281d105422d52073c13f01ce018c0388395009613fc27d848d08f6121c26684cf0dba1b4c0ce81a7247a207c22286e111ee2dcc1a182a100d24cc209fc0e700c600fc025850109fa13ec5b384450dc22ddc025855509fa13ec47d847b09fe2dbc243917b165614045b3888d12fe01bc7e38b790c1a0a540f68b37075a0a24548921f173609245cb40e781ce042c031804b0bfa13f40c886c109f611ec243810722f6323c20b8295095e12c436e81a709a22cac5bc813f12fd041e6d08dc081cf0fac031c04b00c631142468063188a01c402584fd09fe13ec23d8c831b12339c3ca87c108a231740738ce50eca103c243917b0cf22dba031c04b020e3624239803f00e213f427d8d9502de018c2714107807e01c4a5887c30f8a1eb43eb879923b6366427e84fb179a35b41f994b31b2903be64983a718fd01c6025807101de123c01f83e907de31146ca816f09fa13ec271804b0faa1f04a5884771b1103be038803f01de05e46b6810707ee3602083c04b091e30fc6b683f51afa05bc23b8d71020e31fa0bcc04b091e061c62283f507ee05e462c4187809614040c383f508ee0e9c6d294b10f861eb41e983d71b8a06dc6694187809612241d38d9481df012c038848f007e03bc6228d6d059200dc0b6801d030d03be03883f507ee012c038848f031200fc0778c3f1afa360468e816f04c609c44cf40ef809601c4247803f01de37146298d25006e05b4131818681df012c038848f007e2f343d787d9033231640778c3283330e9c01f41798552308c1d38c9280e300fc03887c503ee3502038c7590f421ebc5e68d3100e2331c0bc82110332352a108c04b0aa208443058ba88423264c63a4179809632a40bc8d2b0ac2093a038c7af179a34c43b58d37042232a435c807084230224394801d034a23c45d441f78096121c2368c37296234ea0ccc2111a6d061e5e6917325d503be27e84fb02e61a4427240d5803a061a038c3ed1a9500fe607804b007e121c5ec403f97fe) (ReplayFast.packedGroup 6 0x97c15e8c8703fe24dc162827104d60ce4114828328ee10d44284283926e321c1418851085a47848d788b0858b004412f80cf057a321c02181ff126e168414280c706720bb215ec047019e01a4067825f04e20ce4135801310a651fc18383028573111424f42af802e004c0088a38804300440218020853b12e493c40cf819e0162140c62f0ae20c020dcc0bd01c3195c20f81090525033e02680a900860a041138563053a03ec2618281019e150451b40cf81520a7407d8281008e033c25d848108de17fc2038405082e0382067c043050202a414e80fb15d2007415783770daa28dc92893bd06360b4c0dc80ce855f0a048af8a3681f71c246938d230db20c4c07d429d8086013414082270ac60044103428180a628da120c01d0665086e5778af7098226da01ac0351ab238140178e86842b0f6c215420b8e0a4a6c17941f1a4a23f3202dc4bb00b5041e08387e08373454490e838a8327017ca3b40c380be150205fc1cd114e24445078fc711c2269202fc05f018e030c95580bf0082286a05fc05f017e031c061c375037102fe02f8391067226c417c92ab26f202fc4aa89591206252421d80c2817f07240f880bf0fca1cfc105821504360ae42d08192843728849ca8ade842b26cc9ca8990841728449ca8ad283e326f45728b1703260db441a405f803a017c955804113e5017e574836b00be485a0dcc36b067e0a0419e41b184e2013202ec05d055d065622383dd0855050e2a98047004a050a0bfc6550aa239a20b5c65f0a2d05764d182d923be23e40a3918d06be21ec46c85c505162a5c4a58aed0c3e0574577811f1155057645588330fca1f3427492a481f3023431782bd1f164942068c54105e2274a039c0731c62069406880f90c0e00740ca837081f3016c026820901a20fdc00e8370801f003c9cb405b80e638c4012823f0e32016c06883f701f1016e11f805b036103e607c83708223167c04b8db711d103e610489df0c0d016e0398e3101a20654104805b0c0d034685380731c62009441d80f9210a04dc006804504123ec400e811107e20fbc85a8ebf2166151c2ea80d10072162491590b702de123c040411180fe082c15885cb0bd614aa07cc0731c6203c4104801d02b901fe08882b080e701fc7d88ebf00d6232410a8073208203e485383f71fa2421207cc06b00fe05fc9408227042a3ec475f83c1210a03e484983f127d20a7484e40f980e641047d88ebf0782421403f806b119205ac07c417f9d7e01cc820808900d6085400e8fb1005e15842b1948d203230d4445407380fe01ac03980ef861a130a039c07f00e60014132821a80ff00747d88ebf005e01ac38c90b50a8e03bc0bf820917ee06543ab90a70ffa28b421c83bf2082427484981df0b3e158429f857308c610741a690b700fe0fbc85940efa16a42147d88ebf00d607c41e083bd213a05fc853909313d20bea039cfb11d7e01ac0398209044e03bc85a81b903e2065484e9085170e1fca077c06b119201cc104801d1f623afc07783f707e2429c128909d118210c416240ef80d601cc054943d119208247d88ebf0e3242142a683bd13d6424c0779347208106e68538251048105fe718817f0372429c1df8791212506e60bf83f7216a0fa484e8e311d7e07c47d8417f9c62421438c83bd16c2424a0bdc17b02fe06e20f3c32113fe196c32f91790cbe0bc41a983e9064220ec32d865f2362079c0d080a905461e4421543218cb6197c8af80588617473c1854311a7de24d2186c8eb0af50b3ea4d949c836706cc5fb42c985e60c4c19042199076011425382188223044421141298a5611ac4ae4111884e044409487d08563154ca3c923f0ae50a8e2658326852329a41134241803a175412042198aa600343e88d5a840312a427b419587ea0fa40ca41c186ba0d641ad8b1a82ab247448a891f0f162462066c33102aa0802043c3810af5020604080871e7a03341fa8f36819b02040668f43010e0fe479e40cd9cde00ec04080871e7a0fac79d91db0f2a1e743cf872d07a6102422380c5003a4672040c0871e7a03347a183f701020b3c6f640cd810237b47888e6f010e3cf40f8829107d23cea040c025010239bc7a082a31e863c4400e80871e7a082410f8f3b07d20b22043ce6f010e37b41518f4305623cdc09b800d004a3c4400e82090812151c06885d517ee48ac46082c50eb6058c79d87bf07de0f6450a84430a6e3d02043cf1100d60ac479b8219010e151c7a183f11e760b14204840b1e724fa41138790810f086400e80cd005e0ac479b8387077e18fc3ad87571e761cac3df87710ffa0fc47a185d52336474c2d485ab054a021c2c081c1066a3ab4409841508850b3e1488f1085630ac41e08dec856300741ca82b1077608242b68f3885470a8c0788209059d0a8e1518209026d0b3e788801d059314a479b42b19e6e14a478842a387ee0fc479e8e6f1e76003414e8f10852300741518f368097151c025404d803a013212bc85b1fd502fe21d8de480830a44104804106e603c405f85688407158418582b1239d02fe4ca856323de080c94082c88083095c10480f1017e074c5414035807600d40208dd28597235c45488dd0f12238a164c8311a45095e12b82918412282c17c80f123de363a12bc20901e21c248af81e711e608720f3d15f088d0646898868d2265)) (q (ReplayFast.packedGroup 6 0x4a5c51e819f016622e45338311051a45b452440b38caa02ca01fc01d0aa21954289846d02b605fc41d803f117e210c0a6c4bb147a067c059cb39016500fe32a815b029a2b3c05784bb130a00fc94b916d1659053632a815b0df20a3425d8943252e45b455c403f82b2157c4fe815b0caa05fc23f8551286200643618625279a1be437d823307aa23f459e8b77029a12ec4c29297007e2cb20bfc1d9004a05fa0ecc65500d203ec084827081f3154403986551cd1035e29586611aee082c4b240c38c420b9432240bf803a351a048cdd11bbe379c1278dd280d307f447481fd07fa024417e8147018612ec06b82f703fe07f441d82d9146e29c403484130b7a16d4242846b07e20e6c129859b03b219cc07c80bf07c61a141d7825a83b3237446a93d91151035e00d81fd0122461c17e883b0976035c53880690736317c23585b503b107fe0fe856b01f6006c4ff41fd84a215ac02f805881f3032c7288e59055637ca020c04105fd024604888e91416006a048c09107ee282c07c857a83c7494425b41c783fa0cb431a41558aa65062090c0bb28dd03e609080f9009a16ec078881713be0f7c40040f98036048402685bb01f210b422380f124a228742d0881713be28947e681551246251c72f412180d2013200dc01b018700e4061806903c5030e01c80410036017c01c82fd07ee03c4058d385116100e600d805f007216f451b40398af6006c058806907e215ac11f805f05b208240ff82b111e63fac8878ef1253244bc045803900c6152c87540b18422006e04994a51c9e1c1c34e883b0035024e05885230a5e14cc09080c323aa024c0e382f10e124a8419c81a10405071e2bd8121838e5052061c0b1018602442d0857b0082287448b8a09128e29d2061c093190e16842168447018603c4192833902422772058d281098615c495481a128ee20ec38481c7046e08ac2c9858f132e0ca4519862d0856007405841c78b6a16ec0e39477107608aa0e3c237038e0fc41fb82b10019071e0e38237004a006411881cd0935071e2dd8237041221542a0837906f6068436b8ae9034e246c4848219038d08de11c854f287a51dc6b092a9045606740d0852d0b26163c2d885b5046e0fdc1fd8427069223cc00e82a8846f1c248d881a122be153ca1e8239045608dc2c7899704c6246a11cc54f285908de8d881a10a9e50f4115852d0b26163c19484270c5a0ec49c8422b803208aa118c23109e60fe41f9823728ee1c2407891b10342082441d86812382109c0e34237846213cc9bd423181e208241fc8251047e0ff414a422b8e120e92108d25918aa1644183851283c70bf402641c791e60dba028c025287900660ff8551003202cc2b7864d0ca619541948051107628fa0dfc647113d01462a880190166193432983290ade009406f9277088a01420c6c887052100660c685bd0d5a215400c409d837e20d48db809c82eb20d43f187f90e8a1f843e784df066a1bdc0e381750cc6078c94f923b021e20bc36840dd81ba18620ffc657083e063414941e18ce219d445e41cd894e08420decb0f15ca26f446f8b1710f249ca03dc07b00ba111a0d5c1f300e505ee0bd80e2834f15842614187a3be01ca0b2c55f0985057617281bc813b137c2e3809d02ed04be8e08326825b04bc1744085817a0214182412b92a6240c26f8958824f489c7f590cb1cb644ac8979123006625c2084c33f016503ee07d865f02120dac08ac0d713fd042606b810913fd03ee32f857b0c0202a406b870b13fe078405e40d780be28da067c1d702c902ae02f82c6812b00cc1c34087808a09ea013c0270471014e29e811480a30d0429f40478b720d3a021c043162a487c1b291e711d1010e2428069146d00b615b82cd059100860718011047500562a585472269004e2068bf0802300b4067804700d201440108043002a004c0088053010e490401680210026010c0678051008e01a400a80530442021e474819b0c5e06e41824053933214d44274051805a008417b8053050900b6028802d00420044043819f012a03ec2bd40958dca1b5c36f818705a90146021805101be00b414d4051805a008406780430026014404a862f055e02ac1f580d70c261c144bc80f9888a0a6a06bc27105120a6c92882d28157008431780cf04e200b402382ad051204ac5f84095805a15ea028c02d0af600b401080430a9e277c0f8829a805b033c05585b5019e00440098015002e008402182270156153c2b184c3024e099c31e85a1055e0824023802d117a176404a80f9081e26fc07d8ccf126e1c240b085c1048a12048a9829d00a2035c2d0815d143e007411585290259057650781cd12220a3453a937d135d035e2e0815d0fbe035c11588e282bb283c0e68911051a29d456840f98042010c11380ab0a9e158c26180110026005400b80cf024e22f404a8267055e348c4df4095802e0054008809501f2128a093c2650b2a4c3c2658095063e03e60d3808c81570abc01080cf002609ac05585131b6e08dc11e884f231a057402d40ab819e09ac1388043044e158c01080170ae202ac2cc8231024e0a041a840ab8042033c009826b002e36dc11e884f01f223a2010c0ab0a26033c023802100d202ac00988b2815700840d580ab03fd06ae0ff8043017a014c0d54021804207fa115c22b1c1d07fe06780430022) (ReplayFast.packedGroup 6 0xfdc2228105006651dc31794350aa601f404193870ade0e6c14b820f026a04ec2168001005e0e5402a8b590a221f943f087a70f9a1ed41e1808100f20a2c554839f07462b1456484d90496169c88d85311ff501e603c8afe81031114216808115822d1c6dc8b50810300bc1fa83e9088a00940628081073e2d4c55e8b4d06be02e41b1838d13a102065a58b430b4e136488d947d1e0101562228105006651dc1ca842d0102022c5a28abf169e170c02a408b885a0e542228105289602065678b6b16e6172402ac0b904f100ce01285531176144c0259251076500be02a82d907ea0fdc012807d0aa60204a1e8363005e4aac0418033090a0a8c1a8817080670fdc1fa805505b201f42a98081004a50f40178033010715bc07b8109010500ce1fa805505b20204012943d07d24ef42a9802f0ade0d241b1801d013e0fdc062911d1e0644ec7fe891116d205a42a5848f227900be0129251003a027c02a83e907ee0314025803302aa157c48791071cce4474781948d206e00bc04580a30e461c943af871d0efa01d417281468103027c22280ab0102287204fc05505b20fdc012820905b63842040c947124629d408140558102013402a805f0102154c753899503d60b6c09583f7004a02dc042d25104d603b40e2899880ab02041fb802505b61dd402a848500e50156062802507ee0fd409583e921423b0c71a802f00a902060128081016603e2040c20907ea0fa41fb8025018a02f471a90a11d8600bc039848500ab022c85c90bd010205bc050872b0eb607e47da40158176062c04f4003802a00f404a848500aa122c00190cb0d1e44aa02ac48b0006123c8679133010a3bdc1f881732226022c8678ff104ba14ea001c48b091e015423c83f10162433c8998ef72252444c0b984bf09ce1f543ee82050e5a000c5c4825d1fe102c602a83f108f2432c8958ef12246443c0b984bf09ce1f543ed879f102a2f4428a928880ab123c05880550d76050c1138a208163123c02a848b08f2180409340858656064202ac04b0082015200ac03d002a123c2428479010a44bc89185df1de200746508fea810b18f4025c553285100ce2a98572802b00f404a8485002a04dc12880b0802b09440e6822708f2121416c80690166005494c8feb225e44b48918033091609d4895401584fe02cc0348479090a021431e8791143a00747f5902b21f244bc72d912d2246005402585df0ea61d6406787f70b46465a042c0b304fe02141424095807a082409b821d042605ac12b408f81121db49d340638022012201ec05504a20a1408880631f96025416c8c87126e075401e839d04a20074047806b034a034419c8113038e06f41e38a268227094415f408f9f96025410b801d011e07943ac878102220d9c16c803d1c8e089c03792f905820bba088c063012a0b646438937007a0e7412888e31152237493787e50f4e0f0a04ac251057e04448418251007a0e7410482251c8e088480f8fcb00d202cc8dd80950ea61d7c871865f02260d9c3ab877121ca01bc1e182a50f52174c3f393d511b9044e44f927100de0f0c37e87a910422a04324861d245d04468418a0b21c5034616c914706f60de40a689d2807b0944142803d00ab0944474403d822200f41129082807b0b6408890db034a407c2ad8055007a0dec1bc814d01a100f67e5808f034a407c16c8063190e24dc1048251067200f40e68f4c807b075c00e803d037a0d5c146827305950446089825100c61004088826a8227391c128883b00d2153c00c908321ce3f2c1138e690236023c2b1863d0eb21fdc871865b0c9e0ca429f85d90c09023e2a3854b03c1018e0318407009a044c82481d91f96088484182231c8e046c3ad872b00660074047816325923b42047c4d7003a0134533825103b2088476c8fcb00c643942a390830446391c08d87570ffa044c8248c210ea61d9c4cf81c324de1f8c3a2801d133e4fbc72381391b7e08b4768406383b2158c0ee8063011e263c1ff408f815216c41a540638226412402681d91f96088484182231c8e046c3ad872b07e6437c768808f00c5044e0f4854f268e13cc08941e9a38e100208dc0950236151c0f0d0e7003243920ecc04d146e0566012815906fd05fe5ac8af10e022c3a0adc6cb1615045e4a9894f1276372c4a640d987e20fdc04880a7801a0296012800e81230fec1f883f7012212148a0815b022e152c0f4875b014a036470e8249014d03668a0854b03d21d6c39587530f3e05fc06c82491c4a0aac2358e2082ff37dc6f5858b17a211ac6fa40d981b22264339816f03b1029e72a80a71be10296242914102b6024408b854b03d21d6c39583fb07e20fdc0bf823f04ca37bc06c8261014905fe00283fb0aae2794474411787f60fc4735811702fe395a0ecc63f1be505fe045816f003a14ea0adc48501220fec1f88e071bd2383c155846b1c15024624283fb1bc611ac04840d78e0a035a070c30b0aed010617882f905fa038402084c481c303841784051816620ec0288ea682b302cc113414d8daa1b12095c0b3007e01ca08ac67d025625440f0929c8213144c335850481c301a413840b381c202cc0348271022902ce32b8108807f1954289846d02b605fc41d8551007e09040a69270807f00fc0bf88e8807f195425d803f0df619540bf815b08da154400e85131076))) (q (q (ReplayFast.packedGroup 6 0x3e7c6ff8025000e03640218f951e1e257c1dd91831f361e741f683f90e5a3e6474082771f4100b66ff8209004a001c41d854f00d218f41d288bd01b2010c2ec8f951e1e15243a14027805601a40358027044e01847cb402b902e3e5c0788dff004f0ef41df8f9507ee3e6a012c03f1f3d005600a80178d2e1a8400c80e6802b001c33e801507ee3e542de84f31f423a0401d91fd0f3a1e6439687f7041a18f419b8f93049a22547c1401587fa3e6a005c48301b100160128004801301a4077400581be000600a80270c5a157c3528015004e19443278001004a200400a80270c5e18a40059151000a005ca358025277a193c326861b00560024000842d03e632343e488bd16b2294c4668ba70ba207043b789a31bca19fc083400b802a009c327864d0016000424b4027802a1b9436a861b0056005c0048005004a10b419e80650af6009c25d8639044e477c9de80c706760c940dd81cf028e4f7c3a64027800a009400480150dca00ac36a833d00ca005c013805b002e005436a8005004a0024372802b067a01942bd8027031a082411f8001085a477c45593c3058206dc47c828b071e294c9f581ed0e26051a013c005004a002400a86e500561b5419e80650c72061a005c0150012002c317864f0ca206ac00a800b0c5e4694327862d000a005ca358025277a17c436e86d50056002400088bd174e009c1a880f3109a111418e4027800a005ca35802e8017005418a8005004e0094004857b041200542af8017047e0004062802d23be0b0431c803502b206dc0fd83b7071e294c2c688cd27d6002c0d9402d800a009c012800900ca00540008025100212b40244027802a17c4015864d242d005600a84f50059008629785632665005600a9463004d00560138015137a0a2c4d54015804e00b4216802b053200540a584e902b5005600a802d004e0084587895509d226f40158017047e002406289a302ea056a013c009154a0024485842d005a135c0158af116b2143c3f087cf004e0094928844509d2086c57584491b9612cc5764021805a13a4004802b05160ad43808359004e00040128031004200b426b8017047e10b422281b910ca2ab45558861135624ec5538e1f021a0b0c09980b5289d009e004802d088a11fc12f802d000a005ca35802524a200ac00480c704d60dfc1a88e1b27d20a8c73e4021805a123400881190902009c07181f5004200244858025088a00cc03980b7017a49040cd40338056002421682d9003e05fc9108033022d00b60028001080a013c0028017004a00b409093b2805b00b40288015804a4944015801700120014063826b002a214c144857b00fa0c1c193838500e50146015801700120014063826b0ae201f41a88933057100b602882b9012e0154027802b001200b411e855d235215bc385405180a2005a02ac04f000a005ca358025277a00ac004853f00aa17b417182b90fd609b202ac04f000a005ca35853f004a4ef40158009000246b415c826d06a20b7ca07802109310146002826a809f001400b8001127209aa024c05b002d00b6004825e805700ac0028001055900ae50a801780b200260c9857b002e00940dc80090aa2089c8af86d503a6000422293e9005611a423a9251277a12d419d82e105a500ae01281b90012089c222943d06c6005c2a8852522be1b540e98005000249449de80db080a0cec05d83e705a6225ca02802105c1005e01281b900121544113915f0daa000422293e9002e12440f184ba802f00940dc8009044e11149f4943d06c615448af86d503a6000492893bd067639f41698021092d0026012805f2859001601280690a9e013c00292ab28590016027854f00d200940048005088a16c4a16854f0ade193c1b040058012013c0158005144a0b440d34005805600242d883ed00d209bc02780190002208c248849b000a153c03987ef00e20a3c08c8a43002e035a015c02524a10026002804f0032153c0008025131e1a04a0a8411030611141fc84c3093612440ac9251277a4fa430781f6800b013c0348025287a00642a7807d000a00047348159018e15bc9de802f008e0d441f682a309960c8c00489b5004200b402488af0daa00ac9c382ba809f02ac12f404b80d20aca004c8b50131000600083f707d217e4004403385ba0372004c009000203ec00083f507ee0094026943d00fa154c734808303cd0026063892f00020094004820905b6282c2b44009804a0fd412c822907d210b4004804b006621449168a18809700949de83e907ee2604275815b15dd00260129251064a077c00083f700122604025807d0aa608d42b18158809710b43a782d905b604b2004c4bd000200cc03e857b00120c5c1934033804a0fd412c81df000201f40ac804b03260a8c1a840098aa615ec32d80e08003000401280091d4e014405e402f804a0d8a004c3990002017c1fb80250166057c05e81eb132a02dc0428826800301cc012802f0aa650b4012802f000205642b78207287a0d8c0718025005e0fd4a1e83e9277a154c2b7834907ee01f4041947706c608240a28008805f00041c181f280030094019800105b607c2000c03307ee0fd410480250c7a111408282e7058200bc1f4842d018a083c000805500f2013c03a871f0f020bd4a0d828b28ba24fa03ccedd21e6441410f8fd480ab0fd41f480250412) (ReplayFast.packedGroup 6 0x72c005810f1b7d004e8e287e5103a1bfc5404011a56636fc0758177006e002a006c28d0003027c041801d14ce02dc0008b17002221d443c8339068a0032008c01d14ce000c1384001810602dc02081cb003a299c49b800900e20b640a38955137a1bec9f387e50fce1fb439f872f0002004492e8141032e05b41874011808203240368a1d05ee2b6c0ae81670309000603889bd003a299c0418009028e010405b800101964d842178b0a8003020c00e8a670012051c1a38937000206640254009868e0022007c05b00a600d43c4805e8017137c8e287e30ff21d143f087830fda110437a835b1a5e4acc0a481770cca1e2404d86930bc2047400b8153015a023a004c0930c26000c07f40078486000e00380030306006c02c4007800e01a40018337294a0162003c007000602e405480b4800f0134001c0030b760fb4030842d00d2020c49b8c87001208fc2d084c302ca39a40d6806b034206bc1bc83250672008405b814701322f240e587e50f4e0f24617800703b6005452b828d0d8e2acc8d189aa8007027c2dd8009000601a40078e688013024c0348083254206840cf819d03760bc41328339190e0024001864f0cb60ca404285d90b7a00642b782090016069400880130736018a008c2650c7a01a4046820702f60042009c30926124c04918802c802308fc2d0809f013202740378091005208fc6178e131c12374c6fe8de90a920fe40448369031d002e0348c8700061684113800b0086027c04c800f00460fb42e0818111da4ebc58b8875001b26f405f8ae48013000c03484b90319000e00183f707da0fe400f806901260064295800900f6004424d40098006006c1fb809300d2082411f947300e6004c462806f0a523832001c06901260034113800d003e024c2b78069003214ac023854f0b6a000c9f4804927220fec004940f0929000e00d809f001a007c0498069003214ac05d801100060e549c88a6900ce025407e8c68801b006c0138013001a10f4599400d8a9e007c049801900d216d405886f1003601e4305806b001a042c00880a302fa01fc0748b3328e6049409e402780d201ca00fc03900d2061c034854f098615ec0b281a70a261e4c01c8563270e206400f81af004e10b46ad89d8804f01a4011803f07ee02ea011c0a10019004e02985a1007a004c019803114ea171401d40138026006c0454013812618bc2a780690ade4e1c0118013004e0eda011c069003214ac0b0862f270e007c01189d900c251cc0068646804701a4295802308460fcc1f8849a80470fe41fb849a803f01a400883ab003e008c02480c10166025a024c9d900c2000c1ca9390807f02849c8403d8c7a00e40404027a2f616d4a07400f80860036078800f007e3fac006822f0079003e300800d007a03c41048cfb001e03c411182090092003401e92491fe23c5c7bc854923062c8c3ca879d0f323e6c3af873d0fee015c7e9877d058246947f4802705ca054202bc00d007a460c3ca87c1170a221c1238fe8801f003401e800f1fd50126006801d139d003609b800d0aa609fc0ab808700ee01e402b856f009214d4306805d07e20fa421480ab109e02a202ec07702ae021c02b8553001a04dc2b780490c1a14d403c827f014a01741fb83f50a5602ac9b9884f03cd0126024807d042901de043805700ee029a025cfd912a9005e1af80af027d00160028016805b00b402540bb800a06fa05cc02d01e902de002897480870014021407b800a01ea05ac02d041502ce0028194816300b41d240ab805a04a2053c0050431028e01682548143001448d4047805a011a04fc00507f9027600282be8133001450f4097805a11c204ac02d0369024e00282848117001418c4085805a22f2041c00511d1020600288e680ff0014451407d805a475203cc005230d01d6002883c80cb001441c4061800a111a02fc00511ad016e00288e280ab001446a4053800a2372028c0051135013e00288b0809300b429f4045800a231a020c00511bd00ee00288d2806b00144544033800a2292018c00511fd00be00288da805b001441d402b89da3e1a014cdd91c9a32847024015937a21e4572809d162d00067018029000238dc00a83f7041206c2000ce030a9a0e546eb800104fa38ac06a875b0f3638fc01f91fd1c8900060158041005200044ff402b9c0600a42bd8209002a33ec71b40299c7a09441fe401587ee0fd41f48dd71c8600547204027978a3fa200ac21f1c75003e00e8c2e801703c4104806b001500261fd83f7000a01a42ab83950012062400783fd005202544c88015228e50b200ac8a9137a0a844db400f800a20ec1f88015001e23ca00ac06b002a155c1ca809501b222b40134009800a0fc405383fd072a025401280050aae053c41d823f07e201a400a80090c7a00ac2b7822700c200b406c8b370bb200bc21f8053002d00be30b80d3259e4fca016c83b00d216842958647084625644aa8953129a226c08a852080570e5404a8069059e245c0488646804b001451b401791c6237426c88da802b0014241801700d20064049829a800f0014003801503063e7a003c007004a1b4c41d81eb0af604bc7cf4007804a153c034800700d600ac734400784120094003802b8cb63e7a013c3f707e20034022807e800f08fc0034025847e00ac10485b5004e00b4003c1a71f2e)) (q (ReplayFast.packedGroup 4 0x24dc0064001800a002c01280b700021bfc04f80030106001c01a800d00120d1c217814704d200bc028822909b62f2c3f287e10e7e1e0c3e7800f00be199c9258131086605b40ae81230401003e012866f12190036003802500062394005805b0002027c05b803524de1f843c184df000a01d403286ff003a017c0078149065e04042c291d90b4a17440bc80372566178c98280eb0e4603949278750800f001c01240058106002c002805b1a9e0092002c0b70016001401a8025013e000c17588e500bd0016002808303520092002c00b001a0114012857d010607441a2870906fa4aa4066802b00aa013c00281ef09ea3a7a006c1470016009400080b7008a0d7c2e2805103920a1c027808303a2321c1a28b3905ee00ac02d8055005e188408f400b8106003400580250002027c05b8003156600241a3814712760a7c9f38a030fca0b5c40e8aa10026030c26b81a28017024c01280b700021bfc04f8011028e26c48a38325067200344308865127626ac55184df0292002c08691d88023009405b81cb0002027c00a8c87120e4f9c3f087e30f061d14146886110ca26ac26f801715460cbc0084017804a000c472401585ee027405b82d9004a000437f801513160a9c5114015800202dc26f828d0027000405b80131541002e8e287e30e8a) (ReplayFast.packedGroup 0 0x20c00082d9004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29452 : (runProg 6 (evenMask 217) (s29452,get4 s29452 0) p29452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h106 h112 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R Z7288 u82 82),(R u1 Z4 1)⟩,⟨(R Z965 u87 87),Z5207,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z6076 u70 70),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R Z2987 u26 26),(R Z6752 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4538 u112 112),Z7644,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1186 24),Z5371,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2175 106),(R Z6204 u82 82),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3183,(R (R Z6904 u70 70) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z447 65),(R Z4905 u76 76),Z7783,(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5564 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6463,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7027 u44 44) u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,(R (R Z5048 u76 76) u120 120),Z716,Z716⟩,⟨(R Z1657 u88 88),(R (R Z5870 u112 112) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2701 49),Z6623,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3585,(R Z7186 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7357 u44 44),(R u65 Z27 65)⟩,⟨(R u116 Z1005 116),(R (R Z5234 u26 26) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2022,(R Z6102 u82 82),Z2022,Z2022⟩,⟨(R u63 Z3025 63),Z6787,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4747 u76 76) u112 112),Z7665,(R Z269 u38 38)⟩,⟨(R u24 Z1202 24),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨Z3214,(R Z6930 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4933 u76 76) u112 112),Z7814,(R u15 Z518 15)⟩,⟨Z1497,(R Z5604 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7052 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z5077,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1772 36),Z5980,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2753,(R Z6655 u44 44),Z2753,Z2753⟩,⟨Z3647,(R Z7223 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u76 76),(R Z7429 u44 44),(R u1 Z45 1)⟩,⟨(R u24 Z1077 24),Z5302,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,Z6140,Z2050,Z2050⟩,⟨Z3084,Z6835,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z341 79),(R Z4796 u120 120),Z7690,(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5461 u87 87) u120 120),Z1341,Z1341⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6978 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4960 u76 76) u87 87),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1535,(R Z5706 u120 120),Z1535,Z1535⟩,⟨Z2541,(R Z6551 u44 44),Z2541,Z2541⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5114 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1831 36),(R Z6011 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,(R Z6687 u44 44),Z2806,Z2806⟩,⟨Z3697,(R Z7242 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4313 u26 26) u87 87) u90 90),(R Z7482 u44 44),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z5334 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u106 Z2119 106),Z6168,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3120,Z6868,Z3120,Z3120⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4824 u26 26) u90 90),(R Z7743 u44 44),(R (R Z403 u70 70) u88 88)⟩,⟨Z1402,(R (R Z5521 u26 26) u90 90),Z1402,Z1402⟩,⟨(R (R Z2369 u38 38) u42 42),Z6412,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),(R Z7007 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R (R Z4987 u76 76) u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5751 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6588,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5183 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),(R (R Z6036 u70 70) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),(R (R Z6726 u44 44) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R (R Z7267 u44 44) u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7299,(R u1 Z9 1)⟩,⟨Z970,(R (R Z5218 u87 87) u112 112),Z970,Z970⟩,⟨Z1977,(R Z6080 u70 70),Z1977,Z1977⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6757 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4678 u112 112),Z7650,(R u1 Z200 1)⟩,⟨(R u24 Z1190 24),Z5395,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2179 106),(R Z6211 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3192,(R (R Z6908 u70 70) u82 82),Z3192,Z3192⟩⟩,⟨⟨Z455,(R Z4916 u76 76),(R Z7790 u44 44),Z455⟩,⟨Z1468,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1468,Z1468⟩,⟨(R Z2475 u44 44),Z6472,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3297 127),(R Z7033 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z5054 u76 76) u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),Z6631,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R Z7194 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7377,(R u65 Z32 65)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2028,Z6108,Z2028,Z2028⟩,⟨(R u127 Z3045 127),Z6817,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4754 u26 26) u90 90),Z7669,(R Z273 u38 38)⟩,⟨Z1247,(R (R (R Z5425 u26 26) u87 87) u90 90),Z1247,Z1247⟩,⟨Z2218,Z6255,Z2218,Z2218⟩,⟨Z3219,(R Z6939 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4938 u26 26) u76 76) u90 90),Z7822,(R u79 Z551 79)⟩,⟨Z1503,(R Z5640 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6534,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,Z7067,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z5087,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z5991,Z1791,Z1791⟩,⟨(R Z2776 u38 38),Z6667,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3656,(R Z7229 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4110 u76 76) u120 120),Z7446,(R (R Z87 u70 70) u82 82)⟩,⟨Z1082,(R Z5314 u87 87),Z1082,Z1082⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6843 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4800 u87 87),(R Z7707 u44 44),(R u24 Z359 24)⟩,⟨Z1366,(R Z5487 u87 87),Z1366,Z1366⟩,⟨Z2338,Z6312,Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R Z6983 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z5730,Z1542,Z1542⟩,⟨(R u49 Z2549 49),Z6562,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7123 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z765 15),Z5125,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6016,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u63 Z2826 63),Z6699,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R Z7247 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4370 u26 26) u90 90),(R Z7600 u44 44),Z139⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5338 u26 26) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2163 106),(R Z6182 u82 82),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3151 127),(R Z6877 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4853,(R Z7759 u44 44),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z5531 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6428,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3259 127),(R Z7012 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z678,(R Z5004 u76 76),Z678,Z678⟩,⟨(R u24 Z1617 24),Z5831,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2634 113),Z6599,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7157,Z3519,Z3519⟩⟩,⟨⟨(R Z888 u26 26),(R Z5188 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1951 102),(R Z6044 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2940 113),(R Z6731 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,(R Z7272 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,Z7334,(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R (R Z5223 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2001,(R (R Z6084 u44 44) u70 70),Z2001,Z2001⟩,⟨Z3002,(R Z6762 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R Z4698 u120 120),Z7654,(R u65 Z232 65)⟩,⟨(R u24 Z1194 24),(R Z5408 u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2183 106),(R (R Z6216 u44 44) u82 82),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3197,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4920 u76 76),Z7799,(R (R Z483 u26 26) u42 42)⟩,⟨Z1478,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1478,Z1478⟩,⟨(R Z2479 u44 44),Z6486,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3321,(R Z7041 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5059 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5959,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6635 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R Z7215 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7383 u44 44),(R u1 Z37 1)⟩,⟨Z1058,Z5266,Z1058,Z1058⟩,⟨(R u36 Z2036 36),Z6124,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3056 127),(R Z6824 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4770 u26 26) u90 90),Z7676,(R u15 Z309 15)⟩,⟨Z1274,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1274,Z1274⟩,⟨Z2237,Z6268,Z2237,Z2237⟩,⟨Z3223,(R Z6970 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R Z562 u76 76),(R Z4946 u76 76),Z7828,(R Z562 u76 76)⟩,⟨Z1514,(R Z5650 u120 120),Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7081,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5099 u87 87) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z5998,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2787 102),Z6672,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3668,(R (R Z7233 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4210,Z7461,(R u1 Z101 1)⟩,⟨(R u24 Z1087 24),(R (R Z5323 u87 87) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2105 u42 42),(R Z6152 u44 44),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u116 Z3106 116),Z6856,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4810 u87 87) u120 120),(R Z7723 u44 44),(R u24 Z369 24)⟩,⟨Z1389,(R (R Z5505 u87 87) u112 112),Z1389,Z1389⟩,⟨Z2344,(R Z6332 u44 44),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z6994 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R Z5740 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6567,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3467,Z7138,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),Z5142,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),Z6026,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2863 24),(R Z6713 u70 70),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3735,(R Z7256 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4398 u26 26) u90 90),(R Z7623 u44 44),(R u36 Z160 36)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5348 u112 112),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2167 106),(R Z6190 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3162 127),(R Z6893 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4878,Z7768,(R u1 Z424 1)⟩,⟨(R Z1416 u26 26),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2383 102),Z6444,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R (R Z7017 u44 44) u70 70),Z3264,Z3264⟩⟩,⟨⟨Z690,(R (R Z5009 u76 76) u120 120),Z690,Z690⟩,⟨Z1629,Z5856,Z1629,Z1629⟩,⟨(R u116 Z2688 116),Z6607,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3547,Z7169,Z3547,Z3547⟩⟩,⟨⟨Z934,(R Z5193 u87 87),Z934,Z934⟩,⟨(R u102 Z1956 102),(R Z6062 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2952 113),Z6740,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3769,(R Z7277 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7338 u44 44),(R u65 Z23 65)⟩,⟨(R u24 Z982 24),(R (R Z5230 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2006,(R Z6096 u70 70),Z2006,Z2006⟩,⟨(R Z3013 u90 90),(R Z6774 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4736 u76 76) u87 87),Z7659,(R Z244 u70 70)⟩,⟨(R u24 Z1198 24),(R Z5414 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2187 106),(R Z6228 u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3210,(R Z6920 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4924 u76 76),Z7806,(R (R Z506 u76 76) u90 90)⟩,⟨Z1483,(R (R Z5586 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u49 Z2512 49),Z6494,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3326,(R Z7047 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),Z5068,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5964 u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2739 113),Z6647,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7219 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3993 u26 26) u90 90),(R Z7391 u44 44),(R u1 Z41 1)⟩,⟨(R Z1072 u87 87),(R Z5289 u120 120),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2040,Z6132,Z2040,Z2040⟩,⟨(R u127 Z3063 127),Z6830,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4785 u26 26) u90 90),Z7683,(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R (R Z5439 u87 87) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2271 106),Z6280,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3227,(R Z6974 u70 70),Z3227,Z3227⟩⟩,⟨⟨Z579,(R Z4951 u76 76),Z7838,Z579⟩,⟨Z1528,(R Z5683 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2536 113),Z6544,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7109,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5110 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨Z2797,(R Z6682 u44 44),Z2797,Z2797⟩,⟨Z3684,(R Z7238 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4270,Z7470,(R u65 Z116 65)⟩,⟨(R u24 Z1091 24),(R (R Z5327 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2112 106),Z6163,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3113,Z6863,Z3113,Z3113⟩⟩,⟨⟨Z397,(R (R Z4815 u26 26) u90 90),Z7733,Z397⟩,⟨Z1394,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1394,Z1394⟩,⟨Z2351,Z6348,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7002 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5747 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6582 u44 44),Z2594,Z2594⟩,⟨Z3493,(R Z7147 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5167,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),(R Z6031 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z6721 u70 70),Z2912,Z2912⟩,⟨Z3746,(R Z7263 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z179,(R (R (R Z4411 u26 26) u90 90) u120 120),Z7633,Z179⟩,⟨Z1155,Z5365,Z1155,Z1155⟩,⟨(R u106 Z2171 106),(R Z6198 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3166 127),(R Z6899 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4891 u120 120),(R Z7777 u44 44),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5560 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2401,Z6456,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7022 u44 44) u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z697,(R Z5035 u76 76),Z697,Z697⟩,⟨(R Z1653 u88 88),(R Z5864 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6611 u44 44),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3560,(R Z7181 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z941,Z5200,Z941,Z941⟩,⟨(R u102 Z1964 102),(R Z6067 u70 70),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3806,(R Z7282 u82 82),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7289 u82 82),(R u1 Z5 1)⟩,⟨(R Z966 u87 87),(R (R (R Z5208 u26 26) u87 87) u90 90),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z6077 u70 70),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6753 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4542 u120 120),Z7645,(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1187 24),Z5372,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2176 106),(R Z6207 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3185,(R (R Z6905 u70 70) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4907 u26 26) u76 76) u90 90),Z7786,(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5573 u26 26) u90 90) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6464,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7029 u44 44) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z5050 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1659,(R Z5871 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7189 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7365 u44 44),(R u65 Z28 65)⟩,⟨(R u116 Z1006 116),Z5236,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2024,(R Z6103 u82 82),Z2024,Z2024⟩,⟨(R u63 Z3030 63),(R Z6788 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4748 u76 76) u120 120),Z7666,(R Z270 u38 38)⟩,⟨(R u24 Z1203 24),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2212 u44 44),Z6246,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3216,(R Z6931 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4934 u76 76) u120 120),(R Z7818 u44 44),(R u15 Z519 15)⟩,⟨Z1499,(R Z5605 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z6514 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7061,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),Z5083,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1773 36),Z5982,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2755,(R Z6656 u44 44),Z2755,Z2755⟩,⟨Z3651,(R Z7226 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7433,(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),(R (R Z5307 u112 112) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2054 u38 38),Z6141,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6837,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4797,(R Z7692 u44 44),(R u79 Z344 79)⟩,⟨Z1343,(R Z5462 u87 87),Z1343,Z1343⟩,⟨Z2319,Z6304,Z2319,Z2319⟩,⟨(R u63 Z3236 63),(R Z6980 u70 70),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4962 u76 76) u87 87) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1536,Z5727,Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R Z6552 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7116,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),Z5116,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6012 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u63 Z2814 63),(R Z6688 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,(R (R Z7243 u44 44) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4314 u26 26) u87 87) u90 90),Z7577,(R u65 Z128 65)⟩,⟨Z1096,(R (R Z5335 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2121,(R Z6170 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6869 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4825 u26 26) u90 90),(R Z7749 u44 44),(R Z404 u88 88)⟩,⟨Z1403,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1403,Z1403⟩,⟨(R (R Z2370 u38 38) u42 42),Z6416,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),(R Z7008 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R Z4988 u76 76) u120 120),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6595,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3501,(R Z7153 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z885 u26 26),(R Z5184 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R Z6039 u70 70),Z1911,Z1911⟩,⟨(R u49 Z2927 49),(R Z6727 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,(R Z7268 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7331,(R u1 Z12 1)⟩,⟨(R u24 Z971 24),(R (R Z5219 u87 87) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1978,(R (R Z6081 u44 44) u70 70),Z1978,Z1978⟩,⟨Z2992,(R Z6758 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),(R Z4680 u112 112),Z7651,(R u1 Z201 1)⟩,⟨(R u24 Z1191 24),(R Z5404 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2180 106),(R Z6212 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3194,(R (R Z6909 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z459,(R (R Z4917 u76 76) u112 112),Z7793,Z459⟩,⟨Z1470,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1470,Z1470⟩,⟨(R Z2476 u44 44),(R Z6474 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7036 u70 70),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z5055 u76 76) u120 120),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5955 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6632,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7195 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7378 u44 44),(R u65 Z34 65)⟩,⟨Z1046,Z5260,Z1046,Z1046⟩,⟨Z2029,Z6112,Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6818,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R Z4764 u112 112),Z7671,Z300⟩,⟨(R Z1257 u26 26),(R (R (R Z5426 u26 26) u87 87) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3220,(R (R Z6941 u44 44) u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),(R Z4939 u76 76),(R Z7823 u44 44),(R u79 Z555 79)⟩,⟨Z1504,(R Z5643 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5992,Z1808,Z1808⟩,⟨(R Z2777 u38 38),Z6668,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3661,(R Z7230 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4178 u120 120),(R Z7448 u44 44),Z88⟩,⟨Z1083,(R Z5316 u87 87),Z1083,Z1083⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨(R (R Z3097 u44 44) u52 52),Z6844,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4802 u87 87),(R Z7713 u44 44),(R u24 Z365 24)⟩,⟨Z1371,(R (R Z5496 u87 87) u120 120),Z1371,Z1371⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6985 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,Z5731,Z1546,Z1546⟩,⟨(R u49 Z2550 49),Z6563,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,Z7126,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),(R Z5134 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7250 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4371 u26 26) u90 90),Z7604,Z141⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5339 u26 26) u90 90),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2164 106),(R Z6184 u82 82),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3152 127),Z6880,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4855 u112 112),(R Z7761 u44 44),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5534 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u106 Z2380 106),(R Z6430 u44 44),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),(R Z7014 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z680,(R Z5006 u76 76),Z680,Z680⟩,⟨(R u24 Z1620 24),(R (R Z5832 u112 112) u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2635 113),Z6600,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,(R Z7163 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R Z889 u26 26),(R Z5189 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1952 102),(R Z6054 u70 70),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2943 113),Z6733,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,(R (R Z7273 u44 44) u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,Z7335,(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R (R Z5224 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2002,(R Z6087 u70 70),Z2002,Z2002⟩,⟨(R u106 Z3003 106),(R Z6763 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4710 u112 112) u120 120),(R Z7655 u44 44),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),Z5411,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2184 106),(R Z6219 u82 82),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3200,(R (R Z6913 u70 70) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4921 u76 76),Z7802,(R (R Z484 u26 26) u42 42)⟩,⟨Z1480,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6488,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7044 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),Z5062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6636 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7216 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7384,(R u1 Z38 1)⟩,⟨Z1059,Z5267,Z1059,Z1059⟩,⟨(R u36 Z2037 36),Z6127,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3057 127),Z6825,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4780 u112 112),(R Z7678 u44 44),(R u15 Z314 15)⟩,⟨Z1277,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1277,Z1277⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨Z3224,(R Z6971 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z568,(R (R Z4948 u76 76) u112 112),Z7829,Z568⟩,⟨Z1515,(R Z5651 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3403,Z7106,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5102 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z6000,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2788,(R Z6674 u44 44),Z2788,Z2788⟩,⟨Z3670,(R Z7234 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4242 u120 120),(R Z7463 u44 44),(R u1 Z103 1)⟩,⟨(R u24 Z1088 24),(R (R Z5324 u87 87) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2107 u42 42),Z6155,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u116 Z3108 116),(R Z6858 u44 44),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4811 u87 87),(R Z7725 u44 44),(R u24 Z372 24)⟩,⟨Z1390,(R (R Z5509 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2345,Z6335,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R Z6996 u44 44) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),Z5742,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6568,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3488,Z7141,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z792 79),(R Z5144 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z6027,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2874 24),(R (R Z6714 u70 70) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3739,(R Z7258 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7626 u44 44),(R u36 Z161 36)⟩,⟨(R u24 Z1130 24),(R Z5349 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2168 106),(R Z6194 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3163 127),(R Z6894 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4879 u112 112),(R Z7771 u44 44),(R u1 Z426 1)⟩,⟨(R Z1418 u26 26),(R (R (R Z5539 u26 26) u90 90) u120 120),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6448,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3265 63),(R Z7018 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R Z5010 u76 76),Z691,Z691⟩,⟨Z1644,(R (R Z5857 u112 112) u120 120),Z1644,Z1644⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6608,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,⟨Z3553,Z7172,Z3553,Z3553⟩⟩,⟨⟨Z938,(R (R Z5194 u26 26) u90 90),Z938,Z938⟩,⟨(R u102 Z1958 102),(R Z6063 u70 70),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),Z6741,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3771,(R (R Z7278 u44 44) u82 82),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z7339,(R u65 Z24 65)⟩,⟨Z984,(R (R (R Z5231 u26 26) u90 90) u112 112),Z984,Z984⟩,⟨Z2009,(R Z6098 u70 70),Z2009,Z2009⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩,⟨⟨Z249,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7660,Z249⟩,⟨(R u24 Z1199 24),(R Z5415 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2188 106),(R Z6231 u82 82),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3211,(R Z6926 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z4926 u76 76),(R Z7808 u44 44),Z512⟩,⟨Z1491,Z5587,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6495,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7048 u44 44) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R Z5070 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5971,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2743 113),Z6651,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7220 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3994 u26 26) u90 90),Z7394,(R u1 Z42 1)⟩,⟨Z1074,Z5291,Z1074,Z1074⟩,⟨(R u36 Z2047 36),Z6134,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3068,Z6831,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4786,Z7684,(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),(R Z5456 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6288,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3228,(R Z6975 u70 70),Z3228,Z3228⟩⟩,⟨⟨Z582,(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R Z7844 u44 44),Z582⟩,⟨Z1529,(R Z5698 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6547,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7110,Z3418,Z3418⟩⟩,⟨⟨Z758,(R (R (R Z5111 u26 26) u90 90) u112 112),Z758,Z758⟩,⟨(R u36 Z1819 36),Z6007,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2798 102),(R Z6683 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3686,(R Z7239 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4271,Z7472,(R u65 Z117 65)⟩,⟨(R u24 Z1092 24),(R (R Z5328 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2113 106),Z6164,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u116 Z3114 116),(R Z6864 u44 44),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4821 u26 26) u90 90),Z7734,(R (R Z400 u70 70) u88 88)⟩,⟨Z1399,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1399,Z1399⟩,⟨Z2352,Z6404,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z7003 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4980 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5748 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6583 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7148,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5168 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),(R Z6032 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2914 49),(R Z6723 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3747,(R Z7264 u82 82),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z7638 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1183 24),Z5367,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2172 106),(R Z6199 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3175,(R Z6900 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4894 u112 112),Z7778,(R u65 Z440 65)⟩,⟨Z1429,(R (R Z5561 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6458,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7023 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R (R Z5044 u76 76) u120 120),Z703,Z703⟩,⟨(R Z1654 u88 88),(R Z5865 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6612 u44 44),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,⟨Z3561,(R Z7182 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z951,Z5202,Z951,Z951⟩,⟨(R u102 Z1967 102),(R Z6071 u70 70),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,(R Z6748 u82 82),Z2961,Z2961⟩,⟨Z3810,(R (R Z7283 u44 44) u82 82),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R Z7292 u82 82),(R u1 Z6 1)⟩,⟨Z967,(R Z5211 u87 87),Z967,Z967⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z6078 u70 70),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6754 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z194,(R Z4634 u112 112),(R Z7647 u44 44),Z194⟩,⟨(R u24 Z1188 24),(R Z5393 u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2177 106),(R Z6208 u82 82),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3189,(R (R Z6906 u70 70) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z450 65),(R Z4908 u76 76),(R Z7787 u44 44),(R u65 Z450 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5574 u26 26) u90 90) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6467,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7030 u44 44) u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5051 u76 76) u112 112) u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5879 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6627,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7190 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7372 u44 44),(R u65 Z29 65)⟩,⟨(R u116 Z1016 116),Z5239,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2025,(R Z6104 u82 82),Z2025,Z2025⟩,⟨(R u63 Z3036 63),Z6789,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4749 u76 76),Z7667,(R Z271 u38 38)⟩,⟨(R u24 Z1208 24),(R (R (R Z5420 u26 26) u87 87) u90 90),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2214 u44 44),Z6248,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3217,(R Z6934 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),(R Z4935 u76 76),Z7819,(R u15 Z531 15)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6519,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z7064,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),(R Z5084 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1774 36),Z5984,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2764,Z6659,Z2764,Z2764⟩,⟨Z3652,(R Z7227 u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u76 76),(R Z7439 u44 44),(R u65 Z65 65)⟩,⟨(R u24 Z1079 24),(R Z5311 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2060 102),Z6143,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3094 u44 44),Z6838,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,Z4798,Z7698,Z353⟩,⟨Z1349,(R Z5483 u87 87),Z1349,Z1349⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6981 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1540,(R Z5728 u112 112),Z1540,Z1540⟩,⟨(R u49 Z2547 49),Z6555,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),(R Z5123 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6014,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u63 Z2815 63),Z6695,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R Z7244 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4315 u26 26) u87 87) u90 90),(R Z7592 u44 44),(R u65 Z129 65)⟩,⟨Z1111,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1111,Z1111⟩,⟨Z2128,(R Z6172 u82 82),Z2128,Z2128⟩,⟨(R u63 Z3128 63),(R Z6874 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4827,Z7752,(R (R Z405 u70 70) u88 88)⟩,⟨Z1404,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1404,Z1404⟩,⟨(R Z2372 u38 38),Z6423,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7010 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,(R Z4989 u76 76),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5827,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6596,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7154,Z3506,Z3506⟩⟩,⟨⟨(R Z886 u26 26),Z5185,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1913,(R Z6042 u70 70),Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z6729 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R Z7270 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,Z7332,(R u1 Z15 1)⟩,⟨Z972,(R Z5221 u87 87),Z972,Z972⟩,⟨Z1989,(R (R Z6082 u44 44) u70 70),Z1989,Z1989⟩,⟨(R u106 Z2994 106),(R (R Z6759 u44 44) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4694 u112 112),Z7652,(R u1 Z207 1)⟩,⟨(R u24 Z1192 24),(R Z5405 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2181 106),(R (R Z6214 u44 44) u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3195,(R (R Z6910 u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z460,(R (R Z4918 u76 76) u120 120),Z7797,Z460⟩,⟨Z1471,(R (R Z5579 u26 26) u90 90),Z1471,Z1471⟩,⟨(R Z2477 u44 44),(R Z6476 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,(R Z7037 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),Z5057,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2724,(R Z6633 u44 44),Z2724,Z2724⟩,⟨Z3615,(R (R Z7197 u44 44) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7379,Z35⟩,⟨Z1048,(R Z5264 u112 112),Z1048,Z1048⟩,⟨Z2030,Z6120,Z2030,Z2030⟩,⟨(R u127 Z3050 127),Z6819,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4768,Z7672,(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,Z6260,Z2229,Z2229⟩,⟨Z3221,(R Z6944 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),(R Z4941 u76 76),(R Z7825 u44 44),(R u79 Z556 79)⟩,⟨Z1508,(R (R Z5647 u112 112) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7075,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R Z5091 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5994,Z1809,Z1809⟩,⟨(R Z2778 u38 38),Z6670,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3665,(R Z7231 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u87 87),Z7453,(R u1 Z91 1)⟩,⟨Z1084,(R Z5319 u87 87),Z1084,Z1084⟩,⟨Z2102,(R Z6150 u44 44),Z2102,Z2102⟩,⟨(R u116 Z3099 116),Z6847,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z366,(R Z4807 u87 87),Z7714,Z366⟩,⟨Z1382,(R (R Z5499 u87 87) u112 112),Z1382,Z1382⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R (R Z6987 u44 44) u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1547 u90 90),Z5738,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2551 49),Z6564,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z7130,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z768 15),(R Z5135 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1891,Z6023,Z1891,Z1891⟩,⟨(R u127 Z2849 127),Z6711,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R (R Z7252 u44 44) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4380 u26 26) u90 90),Z7611,Z158⟩,⟨(R (R Z1126 u70 70) u88 88),Z5341,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u106 Z2165 106),(R Z6186 u82 82),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3153 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4856 u120 120),(R Z7762 u44 44),(R u1 Z415 1)⟩,⟨Z1414,(R (R Z5536 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u106 Z2381 106),(R Z6432 u44 44),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),(R Z7015 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R Z5007 u76 76),Z688,Z688⟩,⟨(R u24 Z1623 24),(R Z5834 u112 112),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2636 113),Z6603,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7165 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z917,(R Z5191 u120 120),Z917,Z917⟩,⟨(R u102 Z1953 102),(R Z6055 u70 70),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2946 113),Z6736,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,(R Z7274 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,Z7336,(R u65 Z21 65)⟩,⟨Z978,(R (R Z5227 u26 26) u90 90),Z978,Z978⟩,⟨Z2003,(R Z6088 u70 70),Z2003,Z2003⟩,⟨(R u106 Z3005 106),Z6767,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4733 u76 76),Z7656,(R u65 Z238 65)⟩,⟨(R u24 Z1196 24),(R (R Z5412 u112 112) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2185 106),(R Z6220 u82 82),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3201,(R (R Z6915 u70 70) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4922 u76 76) u87 87),(R Z7803 u44 44),(R u106 Z492 106)⟩,⟨Z1481,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6490,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7045 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z5065,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,(R Z5962 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6639,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7217 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R Z7388 u44 44),(R u1 Z39 1)⟩,⟨(R Z1070 u87 87),Z5287,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2038,Z6130,Z2038,Z2038⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4781 u120 120),(R Z7680 u44 44),(R u15 Z315 15)⟩,⟨Z1280,(R Z5432 u87 87),Z1280,Z1280⟩,⟨Z2240,(R Z6274 u44 44),Z2240,Z2240⟩,⟨Z3225,(R Z6972 u70 70),Z3225,Z3225⟩⟩,⟨⟨Z573,(R (R Z4949 u76 76) u120 120),Z7832,Z573⟩,⟨Z1516,(R Z5659 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6542,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7107,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5103 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z6002,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2789 102),(R Z6675 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3680,(R Z7236 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4258 u26 26) u90 90),Z7467,(R u1 Z104 1)⟩,⟨(R u24 Z1089 24),(R Z5325 u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2108 u42 42),Z6156,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u116 Z3111 116),Z6859,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z375,(R (R Z4813 u26 26) u90 90),(R Z7726 u44 44),Z375⟩,⟨Z1392,(R (R Z5510 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6997 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1552 u90 90),(R Z5743 u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2572 113),Z6574,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7143,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z6028,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2875 24),(R Z6719 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3742,(R (R Z7260 u44 44) u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4409 u26 26) u90 90) u120 120),Z7629,Z162⟩,⟨(R u24 Z1135 24),Z5350,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2169 106),(R Z6195 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3164 127),(R (R Z6896 u44 44) u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,(R Z4880 u120 120),Z7772,Z429⟩,⟨Z1419,(R (R Z5540 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6454,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3267 63),(R Z7020 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R (R Z5032 u76 76) u112 112),Z694,Z694⟩,⟨Z1645,(R Z5859 u112 112),Z1645,Z1645⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6609 u44 44),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3555,(R Z7176 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z939,Z5195,Z939,Z939⟩,⟨(R u102 Z1961 102),(R Z6064 u70 70),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2955 113),Z6742,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R Z7279 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7341,(R u65 Z25 65)⟩,⟨(R u24 Z987 24),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2015,(R Z6099 u70 70),Z2015,Z2015⟩,⟨(R u63 Z3023 63),Z6785,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z261,(R Z4738 u76 76),(R Z7662 u44 44),Z261⟩,⟨(R u24 Z1200 24),(R Z5416 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2189,(R Z6232 u82 82),Z2189,Z2189⟩,⟨Z3212,(R (R Z6927 u44 44) u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z513 15),(R Z4929 u76 76),(R Z7810 u44 44),(R u15 Z513 15)⟩,⟨Z1495,Z5600,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6503,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7049 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z5073 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5972,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6652,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7221 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3995 u26 26) u90 90),Z7424,(R u1 Z43 1)⟩,⟨(R Z1075 u87 87),Z5298,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u36 Z2048 36),Z6136,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4788,Z7687,(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),(R Z5458 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨Z3229,(R Z6976 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4955 u76 76) u87 87),(R Z7848 u44 44),(R Z587 u44 44)⟩,⟨Z1530,(R (R Z5702 u112 112) u120 120),Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7111,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1822 36),Z6008,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2799 102),(R Z6684 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3692,(R Z7240 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4298 u112 112),(R Z7479 u44 44),(R u65 Z118 65)⟩,⟨Z1093,(R (R Z5329 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u106 Z2115 106),Z6166,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u116 Z3115 116),Z6865,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4822 u26 26) u90 90) u112 112),(R Z7736 u44 44),(R Z401 u70 70)⟩,⟨Z1400,(R (R Z5519 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2358,Z6410,Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7004 u44 44) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4983 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6584 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3496,Z7150,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5171,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1901 102),(R (R Z6034 u70 70) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2917 49),(R Z6724 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3749,(R Z7265 u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4454 u112 112),Z7639,(R Z190 u100 100)⟩,⟨(R u24 Z1184 24),(R Z5369 u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2173 106),(R Z6200 u82 82),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3177,(R (R Z6901 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4898 u112 112) u120 120),Z7780,(R u65 Z441 65)⟩,⟨Z1438,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7025 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,(R Z5046 u76 76),Z704,Z704⟩,⟨Z1655,(R Z5867 u120 120),Z1655,Z1655⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6615,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,⟨Z3572,(R (R Z7183 u44 44) u82 82),Z3572,Z3572⟩⟩,⟨⟨Z952,(R Z5204 u112 112),Z952,Z952⟩,⟨(R u102 Z1971 102),(R Z6072 u70 70),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2965,(R Z6749 u82 82),Z2965,Z2965⟩,⟨Z3813,(R (R Z7285 u44 44) u82 82),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,Z7295,(R u1 Z8 1)⟩,⟨(R Z969 u87 87),(R Z5214 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z6079 u70 70),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6756 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4636 u112 112),Z7648,(R u1 Z195 1)⟩,⟨(R u24 Z1189 24),(R Z5394 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2178 106),(R Z6210 u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3191,(R (R Z6907 u70 70) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z452 65),(R Z4910 u76 76),(R Z7789 u44 44),(R u65 Z452 65)⟩,⟨Z1447,(R (R Z5575 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6468,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7032 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z5053 u76 76) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5938,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),Z6628,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,(R Z7191 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7373,(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5243 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2027,Z6106,Z2027,Z2027⟩,⟨(R u63 Z3037 63),(R Z6813 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4752,(R Z7668 u44 44),(R Z272 u38 38)⟩,⟨Z1235,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1235,Z1235⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨Z3218,(R Z6935 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4937 u76 76) u87 87),Z7821,(R u79 Z550 79)⟩,⟨Z1502,(R Z5629 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6520,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R Z5085 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5990,Z1783,Z1783⟩,⟨Z2768,Z6660,Z2768,Z2768⟩,⟨Z3654,(R Z7228 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4106 u76 76) u112 112),Z7445,(R u65 Z70 65)⟩,⟨(R u24 Z1080 24),(R (R (R Z5313 u26 26) u87 87) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6144,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6841,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4799 u26 26) u87 87) u90 90),(R Z7700 u44 44),(R u24 Z356 24)⟩,⟨Z1350,(R (R Z5485 u87 87) u120 120),Z1350,Z1350⟩,⟨Z2329,Z6311,Z2329,Z2329⟩,⟨(R u63 Z3238 63),(R Z6982 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R (R (R Z4966 u26 26) u76 76) u90 90),Z618,Z618⟩,⟨Z1541,(R Z5729 u120 120),Z1541,Z1541⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7121,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),(R Z5124 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6015,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u63 Z2824 63),Z6696,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,(R Z7246 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4316 u26 26) u87 87) u90 90),Z7596,(R u65 Z130 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5337 u26 26) u90 90) u120 120),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2135,(R Z6176 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z6876 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4836,Z7753,Z406⟩,⟨Z1411,(R (R Z5530 u26 26) u90 90),Z1411,Z1411⟩,⟨(R (R Z2373 u38 38) u42 42),Z6426,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z7011 u44 44) u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z677,(R Z4991 u76 76),Z677,Z677⟩,⟨Z1606,(R Z5828 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6598,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7156,Z3517,Z3517⟩⟩,⟨⟨Z887,(R (R Z5187 u112 112) u120 120),Z887,Z887⟩,⟨Z1923,(R Z6043 u70 70),Z1923,Z1923⟩,⟨Z2935,(R Z6730 u70 70),Z2935,Z2935⟩,⟨Z3761,(R Z7271 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7333,(R u1 Z18 1)⟩,⟨Z973,(R (R Z5222 u26 26) u90 90),Z973,Z973⟩,⟨Z1990,(R (R Z6083 u44 44) u70 70),Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R Z6760 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4696 u112 112),Z7653,(R u1 Z213 1)⟩,⟨(R u24 Z1193 24),Z5406,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2182 106),(R (R Z6215 u44 44) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3196,(R (R Z6911 u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z470,(R Z4919 u76 76),(R Z7798 u44 44),Z470⟩,⟨Z1473,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1473,Z1473⟩,⟨Z2478,Z6479,Z2478,Z2478⟩,⟨Z3318,(R Z7040 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z5058 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6634 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R Z7200 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7381,(R u1 Z36 1)⟩,⟨Z1057,(R Z5265 u120 120),Z1057,Z1057⟩,⟨(R u36 Z2035 36),Z6122,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3051 127),Z6822,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4769 u87 87),Z7674,(R u15 Z308 15)⟩,⟨Z1273,(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),Z1273,Z1273⟩,⟨Z2236,Z6267,Z2236,Z2236⟩,⟨Z3222,(R (R Z6966 u44 44) u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z557 79),(R Z4944 u76 76),(R Z7826 u44 44),(R u79 Z557 79)⟩,⟨Z1510,(R Z5649 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6538,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7077 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5098 u87 87) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R Z2779 u38 38),Z6671,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3666,(R Z7232 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4200 u26 26) u90 90),(R Z7456 u44 44),(R u1 Z92 1)⟩,⟨Z1086,(R Z5321 u87 87),Z1086,Z1086⟩,⟨(R Z2104 u42 42),(R Z6151 u44 44),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u116 Z3105 116),(R Z6851 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4809 u87 87) u112 112),Z7717,(R u24 Z367 24)⟩,⟨Z1388,(R (R (R Z5503 u87 87) u112 112) u120 120),Z1388,Z1388⟩,⟨Z2343,(R Z6330 u44 44),Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z6990 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),(R Z5739 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6566,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3465,Z7136,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z5140,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),Z6024,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6712,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3733,(R Z7255 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4390 u26 26) u90 90),Z7617,(R u36 Z159 36)⟩,⟨(R (R Z1127 u70 70) u82 82),Z5346,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R u106 Z2166 106),(R Z6188 u82 82),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3154 127),(R Z6889 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4857,Z7765,(R u1 Z421 1)⟩,⟨(R Z1415 u26 26),(R (R Z5537 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2382 102),Z6436,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z7016 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,(R (R Z5008 u76 76) u112 112),Z689,Z689⟩,⟨(R u24 Z1624 24),(R Z5853 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u116 Z2682 116),Z6604,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3536,Z7168,Z3536,Z3536⟩⟩,⟨⟨Z922,Z5192,Z922,Z922⟩,⟨(R u102 Z1955 102),(R Z6056 u70 70),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2947 113),Z6737,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,(R Z7276 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3849,Z7337,(R u65 Z22 65)⟩,⟨(R u24 Z981 24),(R (R Z5229 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2004,(R Z6095 u70 70),Z2004,Z2004⟩,⟨(R u106 Z3008 106),Z6772,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4735 u76 76),Z7658,(R u65 Z239 65)⟩,⟨(R u24 Z1197 24),(R Z5413 u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2186 106),(R Z6227 u82 82),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3208,(R (R Z6916 u70 70) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4923 u26 26) u76 76) u90 90),Z7804,(R u106 Z503 106)⟩,⟨Z1482,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6492,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7046 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z5067,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5963 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6640,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7218 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7390 u44 44),(R u1 Z40 1)⟩,⟨(R Z1071 u87 87),(R Z5288 u112 112),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2039,Z6131,Z2039,Z2039⟩,⟨(R u127 Z3062 127),Z6829,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4784 u87 87),(R Z7681 u44 44),(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),(R Z5435 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R Z6276 u44 44),Z2241,Z2241⟩,⟨Z3226,(R Z6973 u70 70),Z3226,Z3226⟩⟩,⟨⟨Z577,(R Z4950 u76 76),(R Z7836 u44 44),Z577⟩,⟨Z1520,(R Z5660 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2535 113),Z6543,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3415,Z7108,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5104 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),Z6004,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2796 102),(R Z6676 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3683,(R Z7237 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4262,(R Z7469 u44 44),(R u65 Z115 65)⟩,⟨(R u24 Z1090 24),(R Z5326 u87 87),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2110 106),Z6161,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u116 Z3112 116),Z6862,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z386,(R (R Z4814 u26 26) u90 90),Z7728,Z386⟩,⟨Z1393,(R (R Z5513 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z6999 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6580,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,Z7145,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z6030 u70 70),Z1897,Z1897⟩,⟨(R Z2880 u52 52),(R Z6720 u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3745,(R Z7261 u82 82),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z173,(R (R (R Z4410 u26 26) u90 90) u120 120),Z7632,Z173⟩,⟨(R u24 Z1136 24),Z5351,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2170 106),(R Z6196 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3165 127),(R Z6897 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4890 u112 112),Z7776,(R u65 Z434 65)⟩,⟨Z1425,(R (R Z5541 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u102 Z2394 102),Z6455,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),(R Z7021 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R (R Z5033 u76 76) u120 120),Z695,Z695⟩,⟨Z1648,(R (R Z5863 u112 112) u120 120),Z1648,Z1648⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z6610 u44 44),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3559,(R Z7177 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z940,Z5197,Z940,Z940⟩,⟨(R u102 Z1962 102),(R Z6066 u70 70),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2956 113),Z6744,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R Z7281 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7355,(R u65 Z26 65)⟩,⟨Z1004,(R (R Z5233 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2016,(R Z6100 u70 70),Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z6786,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z268,(R Z4740 u76 76),Z7663,Z268⟩,⟨(R u24 Z1201 24),Z5417,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2203,Z6242,Z2203,Z2203⟩,⟨Z3213,(R Z6928 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z517 15),(R Z4931 u76 76),(R Z7811 u44 44),(R u15 Z517 15)⟩,⟨Z1496,Z5603,Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6507,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z7051 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5074 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),Z5978,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z6654 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R (R Z7222 u44 44) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u26 26) u90 90),Z7426,(R u1 Z44 1)⟩,⟨Z1076,(R Z5299 u112 112),Z1076,Z1076⟩,⟨(R u36 Z2049 36),Z6139,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3075,(R Z6834 u44 44),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z335 79),(R Z4795 u112 112),Z7688,(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5460 u87 87) u112 112),Z1287,Z1287⟩,⟨Z2300,Z6291,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4958 u76 76) u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1534,(R Z5704 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2540 113),(R Z6550 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7113 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5113 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1825 36),(R Z6010 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2801 u120 120),(R Z6686 u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3694,(R Z7241 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4302 u120 120),(R Z7481 u44 44),(R u65 Z126 65)⟩,⟨Z1094,(R (R Z5332 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u106 Z2116 106),Z6167,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u116 Z3117 116),Z6867,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z4823 u26 26) u90 90) u120 120),Z7741,(R (R Z402 u70 70) u88 88)⟩,⟨Z1401,(R (R Z5520 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2364,Z6411,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7005 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4986 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5750 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6587,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5182,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1905 102),(R (R Z6035 u70 70) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z6725 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z7266 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4458 u120 120),Z7643,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1185 24),(R Z5370 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2174 106),(R Z6203 u82 82),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3182,(R (R Z6902 u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4901 u120 120),(R Z7782 u44 44),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5563 u26 26) u90 90) u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7026 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R (R Z5047 u76 76) u112 112),Z709,Z709⟩,⟨(R Z1656 u88 88),Z5868,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3578,(R Z7184 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R Z964 u87 87),(R Z5205 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z6075 u70 70),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2986 u42 42),(R Z6751 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3814,(R (R Z7286 u44 44) u82 82),Z3814,Z3814⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29452 ok29452)
