import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 878304192388087836) (lf 155653) (lf 155653)) (node (lf 4093992973) (lf 1008926169741606936) (lf 4093992973) (lf 4093992973)) (node (lf 48933972369429) (lf 909832138022010900) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130777) (lf 945832893065330700) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476787339) (lf 107215269298240) (lf 11476787339) (lf 11476787339)) (node (lf 134153036513444) (lf 7084369475098456277038) (lf 134153036513444) (lf 134153036513444)) (node (lf 67626206978123) (lf 108858027065400) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 846766893926121508) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 136347495104528) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8043708263219759530048) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1062968266563772504) (lf 942183) (lf 942183)) (node (lf 3178809) (lf 9003001997752602951730) (lf 3178809) (lf 3178809))) (node (node (lf 6509830169) (lf 138546787287056) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 115461539487826) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 7748515291257270468616) (lf 7449960527) (lf 7449960527)) (node (lf 3506553) (lf 8707854102468317904964) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597587) (lf 927848736896958504) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 6863008536317934354460) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 860280998322323492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 7969741118750436147220) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 1008919579315667022) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 9150449847353957941294) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817045) (lf 972882535489667132) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 972867685371740196) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663780156267462668) (lf 927833887449874448) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6567671468958578475016) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 1098987168514752568) (lf 3342661) (lf 3342661))) (node (node (lf 92370051022980) (lf 927827290380009496) (lf 92370051022980) (lf 92370051022980)) (node (lf 1062970471896088716) (lf 122604673957896) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17248952557) (lf 6051198665889813790732) (lf 17248952557) (lf 17248952557)) (node (lf 13086916643) (lf 8707854103567829532742) (lf 13086916643) (lf 13086916643)))) (node (node (node (lf 13221666949) (lf 981880387217866798) (lf 13221666949) (lf 13221666949)) (node (lf 335889) (lf 1008892084881096732) (lf 335889) (lf 335889)) (node (lf 9076798002144061472918) (lf 990896932388569124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 7453367392674450538516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 1008923977362178134) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 9298276001523035996206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1062972120760156228) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 7969840207837843128358) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 1135002771930857488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 8855446074954330406990) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 6272631650169745866760) (lf 15503777959) (lf 15503777959)) (node (lf 3490133) (lf 9002893916859104002108) (lf 3490133) (lf 3490133))) (node (node (lf 8486285992611741450374) (lf 1116988373152940056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 846753699987947532) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 6936723446222775697420) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086916624))) (node (node (node (lf 22541666230281) (lf 1080963977066709046) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308920467) (lf 8855220874082240544808) (lf 16308920467) (lf 16308920467)) (node (lf 8120901717) (lf 1004410480452206634) (lf 8120901717) (lf 8120901717)) (node (lf 1056891) (lf 8117513229723985657876) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 1135030264486920288) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 8265123229802647207990) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537184) (lf 122609640030288) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490079) (lf 7231970447087142141994) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 981890277923356688) (lf 1269903) (lf 1269903)) (node (lf 5973352457) (lf 8855419057754612645974) (lf 5973352457) (lf 5973352457)) (node (lf 15906726059) (lf 8117333079141820743688) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 909834882237677636) (lf 3309923) (lf 3309923))) (node (node (lf 32438747488267) (lf 113255335444504) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 1062954524816015372) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1062926485121597452) (lf 8121147447) (lf 8121147447)) (lf 113260637044760)))) (node (node (node (node (lf 1138821) (lf 107212853379100) (lf 1138821) (lf 1138821)) (node (lf 303117) (lf 1080987063388209176) (lf 303117) (lf 303117)) (node (lf 64327135158341) (lf 945837291984273428) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018073) (lf 9002956940865608237068) (lf 17249018073) (lf 17249018073))) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 118760074313784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 7305757420083579682852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 819740897712504848) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 981890277923520576) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1099000919121363032) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 1062952873400696888) (lf 3506491) (lf 3506491))) (node (node (lf 12953329821) (lf 1008926169741606928) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 666607518017028104) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343)) (node (lf 3375485) (lf 9002920943954426413126) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 1008913530189774888) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 7600923335263932383260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 882810541331480612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298289549712696230074) (lf 8707628896098669903892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 1117005970372755534) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 9298086850338686091310) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 891820484734795844) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018081) (lf 8707836070477622345764) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 1080956277062172688) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1080977167783460942) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 972892974139195448) (lf 3244363) (lf 3244363))) (node (node (lf 56628540137479) (lf 819747494782369816) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028331806795) (lf 1004421473286946824) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 8117234002149041668108) (lf 7852679219) (lf 7852679219)) (node (lf 92369915805712) (lf 8117513259410799607882) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 4765048839) (lf 1080959579020197934) (lf 4765048839) (lf 4765048839)) (node (lf 925713) (lf 8043744272225569259548) (lf 925713) (lf 925713)) (node (lf 5973401685) (lf 1098968476817285156) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719069) (lf 8117450179329202356244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 9297996782744185028662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 122608834707526) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7969939287029645459494) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 1008906378532012048) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 9298276019115222040654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081577) (lf 7305649318299359805448) (lf 16712081577) (lf 16712081577)) (node (lf 3359067) (lf 7969903270327254335548) (lf 3359067) (lf 3359067))) (node (node (lf 2751782949) (lf 927841584031383576) (lf 2751782949) (lf 2751782949)) (node (lf 7583965263) (lf 882782499154460684) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867109) (lf 7231889365801174908940) (lf 68727597867109) (lf 68727597867109)) (lf 123158389325840))) (node (node (node (lf 92368171745412) (lf 878307492936286266) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 990896932791222314) (lf 6510288921) (lf 6510288921)) (node (lf 1007711) (lf 8707854076080038838292) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 85763786211344) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 8265006138411358617658) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961569) (lf 972892981051457618) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 882798990822244394) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 1135012667535654928) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 891787497708126216) (lf 16846250155) (lf 16846250155)) (node (lf 3457393) (lf 945863679390908484) (lf 3457393) (lf 3457393))) (node (node (lf 837765199679471754) (lf 1080977167783411736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 860278798225293332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 846753701128798220) (lf 16712130775) (lf 16712130775)) (lf 117660831105048)))) (node (node (node (node (lf 1138823) (lf 1080971123422527516) (lf 1138823) (lf 1138823)) (node (lf 892941) (lf 6420223628153316507676) (lf 892941) (lf 892941)) (node (lf 64327672078421) (lf 1004421474092253204) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 6272631656766815633428) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 1116999922857476160) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 8264979110216524578862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 882810542942093372) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 882795692287361060) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1008892084880637968) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 8043744292016778559552) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1098999268176199772) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 972885277557686328) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 1117015860944044048) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 105012487716872) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 8707754990291166740488) (lf 16040943791) (lf 16040943791)) (node (lf 3506557) (lf 1062958370958999622) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 878301994572759086) (lf 9463472261) (lf 9463472261)) (node (lf 532527) (lf 9150449837458353291292) (lf 532527) (lf 532527)) (node (lf 135804250415315) (lf 909832139095752740) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 81369229623316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907356971112272592904) (lf 119859854393428) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279021593) (lf 8043744282121173909550) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 945863680263340100) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248821441) (lf 765703199876530214) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 837765192095219728) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 8265105228598277226574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958119) (lf 9002641686692668473352) (lf 1958119) (lf 1958119)) (node (lf 3211601) (lf 1098997064119550008) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120682653817520134) (lf 1116985074618007576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 1098953083654496264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 6936714439023520940044) (lf 16846332147) (lf 16846332147)) (node (lf 107214597963792) (lf 1098993765584617552) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 13355786375) (lf 1135002774548742190) (lf 13355786375) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 9150566931048665137180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 860290894061338662) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 7969885233938512265236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981046450943836164) (lf 1080983770423492698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 8855301946572114755638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1004421477447696454) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 7748434245155675324458) (lf 3490073) (lf 3490073))) (node (node (lf 778263) (lf 864793387331960848) (lf 778263) (lf 778263)) (node (lf 5973270597) (lf 1008926169741606996) (lf 5973270597) (lf 5973270597)) (node (lf 16644882600) (lf 8707601867903835865096) (lf 16644882600) (lf 16644882600)) (node (lf 3375457) (lf 9002956967253887303740) (lf 3375457) (lf 3375457))) (node (node (lf 3825541157) (lf 1116992771199516696) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434513) (lf 909832137485139980) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 8707628891700623392780) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 138551552344080))) (node (node (node (lf 11275411590) (lf 981891933633462330) (lf 11275411590) (lf 11275411590)) (node (lf 12013838485) (lf 8855301938875533361192) (lf 12013838485) (lf 12013838485)) (node (lf 136354476007638) (lf 105015306289202) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105591) (lf 765702100364902436) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 102258473893904) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091067) (lf 981886979388637242) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 990907373118521426) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211559) (lf 1062942977796210730) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 1008919572671741968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 9298167939321234718810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389533805) (lf 1098953083654176776) (lf 8389533805) (lf 8389533805)) (node (lf 3277173) (lf 1098986069003206724) (lf 3277173) (lf 3277173))) (node (node (lf 8633913991695749628042) (lf 123151745450008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 860290892853379092) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 7969876222341210996748) (lf 16577781975) (lf 16577781975)) (lf 123158389325848)))) (node (node (node (node (lf 1204363) (lf 878297596123529256) (lf 1204363) (lf 1204363)) (node (lf 7315365901) (lf 783712102706954268) (lf 7315365901) (lf 7315365901)) (node (lf 64327403610133) (lf 1098983322371915796) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599019) (lf 7969732111551181389844) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 963883580894396494) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 864786791604420654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 122608163618876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 8707745998485074772004) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 783718697226534928) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 9298140903429819285568) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 5460866824533992112136) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 108857020432440) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1135043453861691408) (lf 1400995) (lf 1400995)) (node (lf 129757137682628) (lf 891817738707189768) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 9002956972751445442630) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 927848737299611694) (lf 10000375941) (lf 10000375941)) (node (lf 4362461201) (lf 8855364982673246896156) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164807) (lf 945846088077295652) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 1062930883168108564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570256915) (lf 136352529055828) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232307) (lf 9150593962542034059310) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890977949) (lf 990899676537126980) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 7969759143044550311974) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 981880382318559248) (lf 121508719730829) (lf 121508719730829)) (node (lf 6912860231) (lf 8265123242996786741326) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 7748299118475156291592) (lf 16040911047) (lf 16040911047)) (node (lf 3277139) (lf 7305793462074738245692) (lf 3277139) (lf 3277139))) (node (node (lf 127005875314855) (lf 927837185984806936) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 860278797688422412) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243)) (node (lf 105564055535632) (lf 9002984000946279481426) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 13355901063) (lf 927848737836482614) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 6862972514117985091624) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 860285396771553322) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 945837291111841812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 1080987066810892384) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 981884780365381686) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1098987168514957382) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 93463857528874) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 1116994970222805008) (lf 1319055) (lf 1319055)) (node (lf 5973270537) (lf 1080987063388209236) (lf 5973270537) (lf 5973270537)) (node (lf 7181262891) (lf 765686707202113544) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 7969885260326791331908) (lf 3490145) (lf 3490145))) (node (node (lf 11342749833) (lf 981890277923356696) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192721) (lf 972854491702034444) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582645) (lf 846753699786588172) (lf 16980582645) (lf 16980582645)) (lf 107214061027352))) (node (node (node (lf 9597722763) (lf 1080971125435793466) (lf 9597722763) (lf 9597722763)) (node (lf 16443220133) (lf 8265123222106065813544) (lf 16443220133) (lf 16443220133)) (node (lf 136354476007638) (lf 990896933328093234) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056439) (lf 765702101975515172) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 117653515730960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 8265123232001670463546) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1098993765584724050) (lf 876645) (lf 876645)) (node (lf 3326259) (lf 9003001993354556440618) (lf 3326259) (lf 3326259))) (node (node (lf 4362346525) (lf 119852807913488) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 105013293342740) (lf 15772278987) (lf 15772278987)) (node (lf 138554573168874) (lf 8117414143935113560072) (lf 138554573168874) (lf 138554573168874)) (node (lf 3375481) (lf 9002956971651933814852) (lf 3375481) (lf 3375481))) (node (node (lf 892971) (lf 981902372551442456) (lf 892971) (lf 892971)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 891789697402585100) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 138551552344088))))) (node (node (node (node (node (lf 155655) (lf 878307490923020316) (lf 155655) (lf 155655)) (node (lf 7315365931) (lf 1080983764853276696) (lf 7315365931) (lf 7315365931)) (node (lf 51132995625029) (lf 1004413777510744084) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018101) (lf 972854491232206860) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624270987) (lf 963877535526600768) (lf 13624270987) (lf 13624270987)) (node (lf 134153036513428) (lf 819750795330633774) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398212635) (lf 12818448440) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 972867685371543588) (lf 2023647) (lf 2023647))) (node (node (lf 6107127827) (lf 138546786795536) (lf 6107127827) (lf 6107127827)) (node (lf 516151) (lf 8265069192104676802624) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1062972122102333528) (lf 942187) (lf 942187)) (node (lf 3211577) (lf 882808885621522488) (lf 3211577) (lf 3211577))) (node (node (lf 4362346513) (lf 981902372551442448) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 118760074371160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 7969876220142187741192) (lf 7449927759) (lf 7449927759)) (node (lf 3539321) (lf 9003002007648207601732) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 107213658685480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 9150404801462079504412) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 860285396368900132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846250203) (lf 6567806583544469602324) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 1080977171206242382) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 9298023799943902789678) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 990895278490615868) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050849) (lf 1062939679261327396) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736230924) (lf 92364614205456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 963883575726997582) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 630578718380752904) (lf 7852564549) (lf 7852564549)) (node (lf 3424585) (lf 111056043720760) (lf 3424585) (lf 3424585))) (node (node (lf 1368103) (lf 85767544340504) (lf 1368103) (lf 1368103)) (node (lf 129757137633420) (lf 945830694914506760) (lf 129757137633420) (lf 129757137633420)) (node (lf 140753663541484) (lf 666609714423037964) (lf 140753663541484) (lf 140753663541484)) (node (lf 13086425104) (lf 9003002008747719229510) (lf 13086425104) (lf 13086425104)))) (node (node (node (lf 13221798021) (lf 981891932828155950) (lf 13221798021) (lf 13221798021)) (node (lf 925737) (lf 1080949679992766492) (lf 925737) (lf 925737)) (node (lf 9076798001593970114710) (lf 1004423674189283364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 882786896194338836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161207443) (lf 1080981569252753494) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 7084387493895012302902) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 1098986074036666436) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178773) (lf 8707709970787567370278) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 837769590141796368) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 9150593980134220103758) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081639) (lf 738665109437841416) (lf 16712081639) (lf 16712081639)) (node (lf 3408215) (lf 891816085681651772) (lf 3408215) (lf 3408215))) (node (node (lf 8486322021408760414342) (lf 1135002771930857496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 860290892316508172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 8707610877302113878028) (lf 2007157) (lf 2007157)) (lf 117660831105040))) (node (node (node (lf 1677860873) (lf 1080971125167358006) (lf 1677860873) (lf 1677860873)) (node (lf 102816619585683) (lf 9297942731852075089960) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385241) (lf 945860936517435434) (lf 5973385241) (lf 5973385241)) (node (lf 1056887) (lf 9002956945263654748180) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 1117024662070427760) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9150566945342316298294) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095471648) (lf 122610042732624) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522847) (lf 7305757423382114566186) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1008911876090232848) (lf 1564827) (lf 1564827)) (node (lf 1477229060987322376) (lf 9150566962934502342742) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040943819) (lf 8707628889501600137224) (lf 16040943819) (lf 16040943819)) (node (lf 3342691) (lf 7748542345840383574084) (lf 3342691) (lf 3342691))) (node (node (lf 102816082649227) (lf 963883575726948376) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1098983321835044876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 7231970430594467725324) (lf 7986667575) (lf 7986667575)) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 981891931620196380) (lf 1204357) (lf 1204357)) (node (lf 892965) (lf 1117015860944044056) (lf 892965) (lf 892965)) (node (lf 46734814781461) (lf 1004418175557320724) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284696) (lf 8707836057283482812428) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 9297978763947629002798) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 122610042732600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 846766895268331556) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 864776894657298448) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 1008911876090396736) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1062970471157170268) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 891820483057057848) (lf 3522875) (lf 3522875))) (node (node (lf 15100813469) (lf 1117012562409111568) (lf 15100813469) (lf 15100813469)) (node (lf 15906611403) (lf 738665112055087112) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 891787498379329544) (lf 16175194319) (lf 16175194319)) (node (lf 3391869) (lf 945864778902536262) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 1116999921246863400) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 864776895999770652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 882795693293994020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 9002776801278559600660) (lf 2072701) (lf 2072701))) (node (node (lf 5435957261) (lf 1135020368882270286) (lf 5435957261) (lf 5435957261)) (node (lf 35737953443865) (lf 981880382318870574) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 9002983975657512042532) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 1116985074618007568) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1117005965339295822) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 630578719991365640) (lf 7449927719) (lf 7449927719)) (node (lf 3342667) (lf 990907372917112888) (lf 3342667) (lf 3342667))) (node (node (lf 88858040197222780681601030) (lf 864783491727163416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028197556295) (lf 990866691188293640) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 8707529812508821061644) (lf 8255332403) (lf 8255332403)) (node (lf 107213658325008) (lf 9002956974950468698186) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 9597689991) (lf 1080971124630487086) (lf 9597689991) (lf 9597689991)) (node (lf 4362412049) (lf 8265105201110486532124) (lf 4362412049) (lf 4362412049)) (node (lf 66526426882133) (lf 860280998456541222) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224653501) (lf 8707745989688981749780) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 1008926174237950042) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 7600923349557583544374) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 945864779774967878) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 9002983976757023670310) (lf 3408153) (lf 3408153))) (node (node (lf 221199) (lf 1080963973643681808) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 981902372551442516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16644964582) (lf 738665111048454152) (lf 16644964582) (lf 16644964582)) (node (lf 3391835) (lf 945859281344397372) (lf 3391835) (lf 3391835))) (node (node (lf 31338833174565) (lf 100061195714584) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 1004410478438940684) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 7305676342096147333132) (lf 68727597867093) (lf 68727597867093)) (lf 131952334995472))) (node (node (node (lf 9195012228) (lf 927848738104918074) (lf 9195012228) (lf 9195012228)) (node (lf 12685041829) (lf 7896071247040891846696) (lf 12685041829) (lf 12685041829)) (node (lf 66526963769369) (lf 1004423674591936554) (lf 66526963769369) (lf 66526963769369)) (node (lf 974943) (lf 9003001981259928535060) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 92361661284368) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 972892974609006674) (lf 141302345474209) (lf 141302345474209)) (node (lf 3309861) (lf 9002893906963499352106) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 113255335444496) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 9298167937122211463254) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 74772159856648) (lf 15772246187) (lf 15772246187)) (node (lf 3482023) (lf 972885277557784644) (lf 3482023) (lf 3482023))) (node (node (lf 1053944579064422562) (lf 1117005965339246616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222074355730) (lf 860280997248581652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 7969840193544191967244) (lf 16712130743) (lf 16712130743)) (lf 119857706909720)))) (node (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 4093943821) (lf 6715398554930970476572) (lf 4093943821) (lf 4093943821)) (node (lf 51133264076821) (lf 990896931314827284) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615675) (lf 738671706507608084) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771370446980) (lf 1135014321366990912) (lf 85771370446980) (lf 85771370446980)) (node (lf 135801968418983) (lf 8855274920576303972398) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 882808887433527356) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 7748515306650433257508) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 1080949679992307728) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 8265105220901695832128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 1098999263142862940) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 990899676335603768) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 1135030259721961488) (lf 417827) (lf 417827)) (node (lf 14832672909) (lf 860290892048072712) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 972852292208951304) (lf 16040911055) (lf 16040911055)) (node (lf 3539325) (lf 1098987168514834502) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 837765199141748782) (lf 10000343173) (lf 10000343173)) (node (lf 385041) (lf 7896134290838605381660) (lf 385041) (lf 385041)) (node (lf 119311441748119) (lf 105014366961700) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 945837291111645204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 123156241842260) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404392) (lf 8265123225404600696878) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718556701) (lf 1004418178778546244) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 6936741474914936373286) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 864786790262095888) (lf 103914386137229) (lf 103914386137229)) (node (lf 13222035588) (lf 8855401038958056620110) (lf 13222035588) (lf 13222035588)) (node (lf 2023655) (lf 6051198663690790535176) (lf 2023655) (lf 2023655)) (node (lf 3162451) (lf 1062970465587003448) (lf 3162451) (lf 3162451))) (node (node (lf 100617059377319) (lf 819750793317302296) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 860268902083624972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547)) (node (lf 102258473984016) (lf 1062968266563715152) (lf 102258473984016) (lf 102258473984016)))) (node (node (node (lf 11208351879) (lf 1135014320159031342) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 882810541465698342) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104127525053) (lf 8117459186528457113620) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312403) (lf 1117012565295038554) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 9150449851752004452406) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 990900776048754758) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 9002812842170206535722) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 927843783054671888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4765294601) (lf 1080983764853276756) (lf 4765294601) (lf 4765294601)) (node (lf 16644964520) (lf 6272640657369000624136) (lf 16644964520) (lf 16644964520)) (node (lf 3408225) (lf 9003002003250161090620) (lf 3408225) (lf 3408225))) (node (node (lf 3825541129) (lf 864793387331960856) (lf 3825541129) (lf 3825541129)) (node (lf 7584096337) (lf 945860934504169484) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028083) (lf 9002776796880513089548) (lf 139104933028083) (lf 139104933028083)) (lf 107212852920344))) (node (node (node (lf 11275411588) (lf 1008908582051905594) (lf 11275411588) (lf 11275411588)) (node (lf 16443138213) (lf 9150449844055423057960) (lf 16443138213) (lf 16443138213)) (node (lf 15034163414) (lf 882810542271004722) (lf 15034163414) (lf 15034163414)) (node (lf 2105583) (lf 6936741473815424745508) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 105557411430416) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 1008908577555513402) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 1062964973599031378) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162419) (lf 7969939289228668715050) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 1080977167783411728) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 9150666044325327929434) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 7231970428395444469768) (lf 16175177963) (lf 16175177963)) (node (lf 3309941) (lf 7969939303522319876164) (lf 3309941) (lf 3309941))) (node (node (lf 352293) (lf 131948912214040) (lf 352293) (lf 352293)) (node (lf 981902380672499858) (lf 846758100181942292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 8117450174931155845132) (lf 16577650871) (lf 16577650871)) (lf 131952334995480)))) (node (node (node (node (lf 1335435) (lf 878301994170105896) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 1098959680724262932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 8117306064141126238228) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220062870) (lf 7896071250339426730030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029609626) (lf 945860937725395004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 891802891542118436) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 819747494782369808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922720) (lf 8855446067257749012544) (lf 140750441922720) (lf 140750441922720)) (node (lf 1089999768120737954) (lf 6051162634893771505672) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3178821) (lf 945864778902454328) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 783712100156669976) (lf 1466531) (lf 1466531)) (node (lf 120959836651660) (lf 891787499385962504) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584194641) (lf 8117540244724680163336) (lf 7584194641) (lf 7584194641)) (node (lf 3441023) (lf 8117540278809540624454) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 95668451049518) (lf 11074117765) (lf 11074117765)) (node (lf 7583834159) (lf 9150512887853136592924) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571270) (lf 972882533879054372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 1098959680723943444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 138551552344148) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 9298167915131978907694) (lf 67624059232299) (lf 67624059232299)) (node (lf 16980353243) (lf 1004423676336767044) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 972868784883171366) (lf 3375377) (lf 3375377))) (node (node (lf 6936696433977169445004) (lf 1008901980485435408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6912925767) (lf 8855419053356566134862) (lf 6912925767) (lf 6912925767)) (node (lf 16040911015) (lf 8117233999950018412552) (lf 16040911015) (lf 16040911015)) (node (lf 3293523) (lf 882808886426894396) (lf 3293523) (lf 3293523))) (node (node (lf 100617059360903) (lf 95663149137944) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 860280996711710732) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 8117306059743079727116) (lf 16846315731) (lf 16846315731)) (node (lf 107215269134352) (lf 8707854110164899299410) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 13356032135) (lf 107214598209590) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 105014769418282) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 972858889278717972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691192343) (lf 1080987068958376032) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 1080963973643927606) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 972888583004946506) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 972870983906426922) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 927847081589604368) (lf 1564833) (lf 1564833)) (node (lf 5973352517) (lf 1117015860944044116) (lf 5973352517) (lf 5973352517)) (node (lf 16040960235) (lf 6936741458422261956616) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795))) (node (node (lf 92919873962120) (lf 1008911876090232856) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396716473473078771728) (lf 1004421473555382284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138555110105330) (lf 882782497342423052) (lf 138555110105330) (lf 138555110105330)) (lf 107214597963800))) (node (node (node (lf 10403029131) (lf 1116999922454822970) (lf 10403029131) (lf 10403029131)) (node (lf 16443220117) (lf 9150566937645734903848) (lf 16443220117) (lf 16443220117)) (node (lf 16644833497) (lf 1098983324385181746) (lf 16644833497) (lf 16644833497)) (node (lf 2056431) (lf 7969759141945038684196) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 119852807421968) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730652) (lf 8855446063959214129210) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 990910678095855704) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 972875381952938034) (lf 3359031) (lf 3359031))) (node (node (lf 6509830173) (lf 123151745450000) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 105015306608690) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 8707709954294892953608) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 8117540277710028996676) (lf 3408249) (lf 3408249))) (node (node (lf 4093992997) (lf 1008923970718318616) (lf 4093992997) (lf 4093992997)) (node (lf 51133264076883) (lf 891817739512496148) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 7969885229540465754124) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 783715955829489692))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927831143905607708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315218445) (lf 1117012562409111576) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045651) (lf 122605479264276) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283609) (lf 1062926485121794060) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11476885643) (lf 981890282822516800) (lf 11476885643) (lf 11476885643)) (node (lf 134152365310100) (lf 8264961095818015064110) (lf 134152365310100) (lf 134152365310100)) (node (lf 67626072694859) (lf 115461539381304) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 1062939679261130788) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 756690501989793808) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 9150512907644345892928) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1098997069152944216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 103359462211640) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 1008923970718318608) (lf 6509830161) (lf 6509830161)) (node (lf 14832722117) (lf 120959097626716) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 8117450172732132589576) (lf 7449731119) (lf 7449731119)) (node (lf 3187075) (lf 909835981749305414) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 963877533915988008) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8264979100320919928860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 105014366765092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250171) (lf 765693304271880212) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 1080977173353726030) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 8265069182209072152622) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 1062954528037240892) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 7969939285930133831716) (lf 17249050817) (lf 17249050817))) (node (node (lf 86322065875085) (lf 963862685005709328) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 981897974504915022) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 6936606350433440595976) (lf 7852564517) (lf 7852564517)) (node (lf 3457353) (lf 118753162035256) (lf 3457353) (lf 3457353))) (node (node (lf 30239724216359) (lf 1116978477548142616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 972882532000006152) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771)) (node (lf 89620666875920) (lf 945866977925791818) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 1105927) (lf 1008901984982138926) (lf 1105927) (lf 1105927)) (node (lf 532497) (lf 1116978477548601372) (lf 532497) (lf 532497)) (node (lf 1777753) (lf 1062954526426628132) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 7748515297854340235284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 837769591886659638) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 1098986069003329604) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 7969876236634862157862) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 864791188308672528) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 9298167932724164952142) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175128745) (lf 6936714436824497684488) (lf 16175128745) (lf 16175128745)) (node (lf 3424599) (lf 8117459208518689669180) (lf 3424599) (lf 3424599))) (node (node (lf 8486322024707295297670) (lf 837769590141796376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 846753702135431180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 765688906225369100) (lf 68727597867123) (lf 68727597867123)) (lf 119859854393360))) (node (node (node (lf 2751602697) (lf 1116999922186387510) (lf 2751602697) (lf 2751602697)) (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426865689) (lf 972882534281707562) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056863) (lf 8707836061681529323540) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1135039060579942512) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 9150666024534118629430) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471083827036192) (lf 122610311200848) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178789) (lf 846770193803214890) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 1080969471201902608) (lf 1826971) (lf 1826971)) (node (lf 1477229061658427400) (lf 9298140915524447191126) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16040943787) (lf 846751500763332616) (lf 16040943787) (lf 16040943787)) (node (lf 3285391) (lf 8117477227315245695044) (lf 3285391) (lf 3285391))) (node (node (lf 129205167055019) (lf 981897974504865816) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 1098955282677751820) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 7305757406889440149516) (lf 16712130803) (lf 16712130803)) (lf 13086916632)))) (node (node (node (node (lf 1335429) (lf 1008895937198424092) (lf 1335429) (lf 1335429)) (node (lf 499725) (lf 1117024657037197336) (lf 499725) (lf 499725)) (node (lf 64327135158293) (lf 972882532805312532) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 1946296333) (lf 1080969474624847936) (lf 1946296333) (lf 1946296333)) (node (lf 31339772698647) (lf 7084387489496965791790) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 120952655151160) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 8707709969688055742500) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 927827290380009488) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1080969471202066496) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1062970465587028060) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 107757508788280) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 1135026961187029008) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 860278797419986952) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 7748524298456525225992) (lf 16175194287) (lf 16175194287)) (node (lf 3416479) (lf 972886377069412422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1135014319756378152) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 8265006121918684200988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1004410480049553444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 846758097833099284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214731785) (lf 117660831105108) (lf 2214731785) (lf 2214731785)) (node (lf 66524816023593) (lf 1008901980485746734) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 1004413780731969604) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952545) (lf 8707854084876131860516) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 1134999473395925008) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 1135020364117213262) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 7969624018563054534664) (lf 7986798631) (lf 7986798631)) (node (lf 3359055) (lf 1098993765584617528) (lf 3359055) (lf 3359055))) (node (node (lf 88859811120685952419553314) (lf 92364614205464) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556239) (lf 1004423672310235144) (lf 61028197556239) (lf 61028197556239)) (node (lf 7718199347) (lf 6272631652368769122316) (lf 7718199347) (lf 7718199347)) (node (lf 95668450738192) (lf 9003002010946742485066) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 10134560903) (lf 1116988376039227438) (lf 10134560903) (lf 10134560903)) (node (lf 7583834129) (lf 8265123215508996046876) (lf 7583834129) (lf 7583834129)) (node (lf 48934106603545) (lf 860285396503117862) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664527069) (lf 9002893894868871446548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46731190542357) (lf 1008926176385433690) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 864791189650931766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 972886383981690950) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 7231925411090868355114) (lf 3424537) (lf 3424537))) (node (node (lf 778267) (lf 1116992771199516688) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 1008923970718318676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855912) (lf 7969732104954111623176) (lf 136355549855912) (lf 136355549855912)) (node (lf 3490139) (lf 1062952873400860732) (lf 3490139) (lf 3490139))) (node (node (lf 3825541159) (lf 981884780365135896) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 891817738975625228) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306045013) (lf 765688907835981836) (lf 66528306045013) (lf 66528306045013)) (lf 131954482479120))) (node (node (node (lf 92368171745412) (lf 107214866645050) (lf 92368171745412) (lf 92368171745412)) (node (lf 12685041813) (lf 8043645199630836695080) (lf 12685041813) (lf 12685041813)) (node (lf 8120901657) (lf 1062954526829281322) (lf 8120901657) (lf 8120901657)) (node (lf 115457138689183988937637950) (lf 9003074038853966594068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 95660598820880) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 9150449853951027707962) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564942040) (lf 1004421478253002834) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 891806190077001770) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 963883575726948368) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 8855446081551400173658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 945830694041878536) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506545) (lf 990899676335702084) (lf 3506545) (lf 3506545))) (node (node (lf 1053937981793255562) (lf 1135020364117164056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 8707709956493916209164) (lf 16577880279) (lf 16577880279)) (lf 119859854393368)))) (node (node (node (node (lf 1335431) (lf 1135014318951071772) (lf 1335431) (lf 1335431)) (node (lf 7315365925) (lf 7084333436405832597532) (lf 7315365925) (lf 7315365925)) (node (lf 64327403610181) (lf 990873288258060308) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255135803) (lf 7231862348601457147924) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 113260637093966) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 9150422825756193669166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675210) (lf 1004410481660166204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 7969876235535350530084) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 1116978477548142608) (lf 14698373275) (lf 14698373275)) (node (lf 106115624304800) (lf 8265123235300205346880) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 1099008064269221996) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1062957271447273528) (lf 3506497) (lf 3506497))) (node (node (lf 1351843) (lf 1117024657037197328) (lf 1351843) (lf 1351843)) (node (lf 15906414733) (lf 882810539452432392) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 1062924286098538504) (lf 16040911023) (lf 16040911023)) (node (lf 3359103) (lf 7969939304621831503942) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 864786796906020910) (lf 11074084997) (lf 11074084997)) (node (lf 925743) (lf 8043708243428550230044) (lf 925743) (lf 925743)) (node (lf 135804250415303) (lf 122606553006116) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329235005) (lf 972858889278521364) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 123158389325908) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 8855419035764380090414) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 972885278027612228) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 7231889380094826070054) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 927837185984806928) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 6272559592575707807752) (lf 1892551) (lf 1892551)) (node (lf 3195219) (lf 1098999263142838328) (lf 3195219) (lf 3195219))) (node (node (lf 96218610196615) (lf 837765192095219736) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 666609717040283660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515)) (node (lf 102259078152208) (lf 1098999263142838352) (lf 102259078152208) (lf 102259078152208)))) (node (node (node (lf 13355835527) (lf 878304194132918326) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 8855446047466539712540) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901719) (lf 1062954526560845862) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131228) (lf 9002902902068126203924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312389) (lf 1117012567442522202) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 7896134305132256542774) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 846770192461004842) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 1008908577555300368) (lf 1319067) (lf 1319067)) (node (lf 5973352519) (lf 1117012562409111636) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 6936723444023752441864) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 891820483728162884) (lf 3440993) (lf 3440993))) (node (node (lf 11342766245) (lf 1116994970222805016) (lf 11342766245) (lf 11342766245)) (node (lf 6510223377) (lf 945832893937762316) (lf 6510223377) (lf 6510223377)) (node (lf 16712114419) (lf 6936777489418304241676) (lf 16712114419) (lf 16712114419)) (lf 107213658325016))) (node (node (node (lf 5033271307) (lf 1008913531397734458) (lf 5033271307) (lf 5033271307)) (node (lf 16443138197) (lf 8265069178910537269288) (lf 16443138197) (lf 16443138197)) (node (lf 136354476007638) (lf 972882534818578482) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105567) (lf 7231889378995314442276) (lf 2105567) (lf 2105567))) (node (node (lf 84628054144109948558278664) (lf 113254932348944) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980123837) (lf 8043744288718243676218) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909216) (lf 1062964968028889170) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195187) (lf 9002956957358282653738) (lf 3195187) (lf 3195187))) (node (node (lf 2214830105) (lf 1117005965339246608) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 9298239996915272777818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 7305757404690416893960) (lf 16980484331) (lf 16980484331)) (node (lf 3342709) (lf 8117513256112264724548) (lf 3342709) (lf 3342709))) (node (node (lf 499755) (lf 136347495596056) (lf 499755) (lf 499755)) (node (lf 1089988771729391762) (lf 882810540257738772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 8707745985290935238668) (lf 2039929) (lf 2039929)) (lf 131954482479128)))) (node (node (node (node (lf 1597579) (lf 864783498371137576) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 8855220867485170778140) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 1099000914557960212) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 8707601874500905631764) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 981897981551394894) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 8265006131814288850990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 945859282216828988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 7969885242734605287460) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 837761893560287248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 9298167925027583557696) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 6124949611188743929864) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 972886377069330488) (lf 3260741) (lf 3260741))) (node (node (lf 10773348921001831055364) (lf 819740897712504856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129755929673868) (lf 1004411577682149384) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132323242064) (lf 8707836055084459556872) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3506559) (lf 8707836089169320017990) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221601413) (lf 107214061338670) (lf 13221601413) (lf 13221601413)) (node (lf 7583686673) (lf 9298086840443081441308) (lf 7583686673) (lf 7583686673)) (node (lf 8191327264458147414166) (lf 972867685841567780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 9002857866071852417044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 9150666020136072118318) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 1062957277017636932) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 7231970444888118886438) (lf 3408145) (lf 3408145))) (node (node (lf 8117288054694580748428) (lf 1080959575597105168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687948871) (lf 9150566958536455831630) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 8117450201319434911804) (lf 3342675) (lf 3342675))) (node (node (lf 6715398561535624495238) (lf 1008901980485435416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 860285394758287372) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 8707601870102859120652) (lf 16846315699) (lf 16846315699)) (node (lf 113260637044752) (lf 9003002015344788996178) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 1122313) (lf 981891933365026870) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 783718699776720936) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 860290894329774122) (lf 66526963769429) (lf 66526963769429)) (node (lf 9335178535360133824700) (lf 1098959680724140052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838675991) (lf 1117015865977405536) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 8043744286519220420662) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095537232) (lf 972888576562495562) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359007) (lf 1062942977796014122) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 105558753935376) (lf 1826977) (lf 1826977)) (node (lf 5436383241) (lf 1135030259721961556) (lf 5436383241) (lf 5436383241)) (node (lf 16846266603) (lf 765686708812726280) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 8707755023276515573828) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 1080969471201902616) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 990896930777956364) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 891789696731381772) (lf 2023543) (lf 2023543)) (lf 107214866432024))) (node (node (node (lf 11476770955) (lf 1135014320964337722) (lf 11476770955) (lf 11476770955)) (node (lf 16443023509) (lf 8855446054063609479208) (lf 16443023509) (lf 16443023509)) (node (lf 1794139) (lf 105015977410616) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 8707628904894762926116) (lf 2056415) (lf 2056415))) (node (node (lf 1946378259) (lf 123151744958480) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 927847081992372288) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 990910671653404760) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 882803388868755506) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 131948912214032) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 12818571320) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 7305793433487435923464) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 8707836088069808390212) (lf 3424633) (lf 3424633))) (node (node (lf 2885984269) (lf 1080981565829988376) (lf 2885984269) (lf 2885984269)) (node (lf 48933972369477) (lf 891794096455729172) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070710259286072) (lf 8707754992490189996044) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 878297595318222876))))) (node (node (node (node (node (lf 1106053) (lf 927848736091652124) (lf 1106053) (lf 1106053)) (node (lf 499749) (lf 1135026961187029016) (lf 499749) (lf 499749)) (node (lf 51132995624981) (lf 945860935041040404) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114393) (lf 1098955282677628940) (lf 16712114393) (lf 16712114393))) (node (node (lf 13624369291) (lf 981891934036115520) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675118133396) (lf 8855256906177794457646) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608357357961290) (lf 115455096930360) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1958079) (lf 7231970443788607258660) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 783712100156669968) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9298086860234290741312) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1098997064119607384) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 972880879511109688) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 1117010363385823248) (lf 6510092321) (lf 6510092321)) (node (lf 15906463941) (lf 630578720997998600) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 8707745983091911983112) (lf 16175194347) (lf 16175194347)) (node (lf 3219847) (lf 7748542346939895201862) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 981891932425502760) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 9150422815860589019164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 860290893927120932) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7969759133148945661972) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957193) (lf 1117005968225271886) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 9150512897748741242926) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 1098983325056270396) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018097) (lf 8117513238520078680100) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 1008898681950502928) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1008919572671791182) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 129749620490296) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 783718697226534936) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 972852292678778888) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 7969660049559096819724) (lf 7852679251) (lf 7852679251)) (node (lf 107212852920336) (lf 1098989367538090058) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 2617319431) (lf 1008913530592428078) (lf 2617319431) (lf 2617319431)) (node (lf 925761) (lf 1134992876326518812) (lf 925761) (lf 925761)) (node (lf 53332287348821) (lf 1098983323445657636) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067180221) (lf 7969876226739257507860) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161436819) (lf 1117010368419266646) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 9150422830154240180278) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 108864469598278) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293461) (lf 8117450189224807006246) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 100061195714576) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 9150666037728258162766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16711999657) (lf 7231862342004387381256) (lf 16711999657) (lf 16711999657)) (node (lf 3490135) (lf 8707755018878469062716) (lf 3490135) (lf 3490135))) (node (node (lf 1384489) (lf 864791188308672536) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 882810539720867852) (lf 6510223439) (lf 6510223439)) (node (lf 66528306159701) (lf 6936741460621285212172) (lf 66528306159701) (lf 66528306159701)) (lf 123156241842192))) (node (node (node (lf 2751668233) (lf 1135014320695902262) (lf 2751668233) (lf 2751668233)) (node (lf 133602945163411) (lf 9150404808059149271080) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967257) (lf 972870984376451114) (lf 8120967257) (lf 8120967257)) (node (lf 1007735) (lf 9002983966861419020308) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1135043458626453624) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 7600923351756606799930) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474265) (lf 134155384815696) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 8707709972986590625834) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 1116998268757737488) (lf 1237135) (lf 1237135)) (node (lf 1477229061658411016) (lf 8855446079352376918102) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16846250187) (lf 882780298319167496) (lf 16846250187) (lf 16846250187)) (node (lf 3441009) (lf 9002920942854914785348) (lf 3441009) (lf 3441009))) (node (node (lf 129205167022219) (lf 1008919572671741976) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438002440724053245970) (lf 860277698713649172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 7453331359479384997900) (lf 16712130791) (lf 16712130791)) (lf 117658683621400)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 892989) (lf 1135043453861691416) (lf 892989) (lf 892989)) (node (lf 51133264076869) (lf 972858889748545556) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615723) (lf 9003074034455920082956) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537246859) (lf 1080971125838446656) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 7600896323561772761134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 129755190755384) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 7305793448880598712356) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 85767544340496) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1135012667535818816) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 945863679390810168) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 1080987063388209168) (lf 303139) (lf 303139)) (node (lf 15906463885) (lf 860280996443275272) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 7969885227341442498568) (lf 16040943823) (lf 16040943823)) (node (lf 3441021) (lf 990900775847329862) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 819750800632234030) (lf 4630814725) (lf 4630814725)) (node (lf 385065) (lf 8855301932278463594524) (lf 385065) (lf 385065)) (node (lf 119311441748167) (lf 891817740586237988) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889558125) (lf 882786895388934164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5435957257) (lf 119857706909780) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023577) (lf 1116988373153251374) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 122608700489796) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 9003074047650059616292) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 819750793317302288) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8707493781512778776584) (lf 6912794663) (lf 6912794663)) (node (lf 3490127) (lf 1062968266563715128) (lf 3490127) (lf 3490127))) (node (node (lf 88859811084653856798556166) (lf 1080956277062172696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100948774286038799349235726) (lf 1062924286098661384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 738667308461096972) (lf 16577896691) (lf 16577896691)) (node (lf 107214061027344) (lf 990907372917112912) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 11208302727) (lf 1116999921649516590) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 105014500982822) (lf 6510288983) (lf 6510288983)) (node (lf 139104664527037) (lf 7748524305053594992660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981044251920580612) (lf 1080983768276009050) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 8043645207327418089526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 972886377539240006) (lf 778327) (lf 778327)) (node (lf 3473689) (lf 7305712387385840779306) (lf 3473689) (lf 3473689))) (node (node (lf 188431) (lf 1135007169977434128) (lf 188431) (lf 188431)) (node (lf 5436399685) (lf 1080981565829988436) (lf 5436399685) (lf 5436399685)) (node (lf 16108011688) (lf 8117306057544056471560) (lf 16108011688) (lf 16108011688)) (node (lf 3318163) (lf 1098981670956695612) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 1080963973643681816) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 891789698409218060) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 7969759128750899150860) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 136352529055760))) (node (node (node (lf 92368171745412) (lf 963877535123947578) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443220147) (lf 8265006128515753967656) (lf 16443220147) (lf 16443220147)) (node (lf 136904298930391) (lf 1098983323848310826) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105595) (lf 7969741127546529169444) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 100059182202896) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 8265069188806141919290) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764448) (lf 990907379560972370) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 8707755008982864412714) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 981897974504865808) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 1062924286098341896) (lf 1941613) (lf 1941613)) (node (lf 3178869) (lf 1062957271447371844) (lf 3178869) (lf 3178869))) (node (node (lf 1053944578863022218) (lf 119852807913496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 105013293023252) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 882782498147827724) (lf 16577880247) (lf 16577880247)) (lf 123156241842200)))) (node (node (node (node (lf 1597575) (lf 783718705078321192) (lf 1597575) (lf 1597575)) (node (lf 7315169293) (lf 7600842270470639566876) (lf 7315169293) (lf 7315169293)) (node (lf 48933972254741) (lf 1062954525352886292) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599027) (lf 7748371182666264117268) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 113262784577614) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 7600923345159537033262) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191345281055680184474) (lf 1004413780195098684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 8117450188125295378468) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 1134992876326060048) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 9150566950839874437184) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1099008059235991647) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 1098986069003108408) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 1135039055815114768) (lf 1368227) (lf 1368227)) (node (lf 15906611341) (lf 882780300131205128) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 8117513223126915891208) (lf 16040714415) (lf 16040714415)) (node (lf 3383707) (lf 8117513257211776352326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 878307492130979886) (lf 13221568645) (lf 13221568645)) (node (lf 3154452497) (lf 8265069172313467502620) (lf 3154452497) (lf 3154452497)) (node (lf 119311441649815) (lf 945860936114782244) (lf 119311441649815) (lf 119311441649815)) (node (lf 68726792364093) (lf 990873288056438804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 131954482479188) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 8855446057362144362542) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 1004421477313478724) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 7305676356389798494246) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 95663149137936) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839118407) (lf 9298122896727891165262) (lf 5839118407) (lf 5839118407)) (node (lf 1892519) (lf 7231790284410349322248) (lf 1892519) (lf 1892519)) (node (lf 3227987) (lf 1099008059235991608) (lf 3227987) (lf 3227987))) (node (node (lf 100616656707719) (lf 864786790262095896) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 860277698176778252) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 738667310071709708) (lf 16577880275) (lf 16577880275)) (node (lf 107214866432016) (lf 8117540285406610391122) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 11208417415) (lf 878307492667850806) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 9298167905236374257692) (lf 12550856883) (lf 12550856883)) (node (lf 5973401625) (lf 1098983323579875366) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 7748542319452104507412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1098987168514752575) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 882798990016839722) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 1080966172666970128) (lf 1319063) (lf 1319063)) (node (lf 5436399625) (lf 1135026961187029076) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 6567806576947399835656) (lf 7315742795) (lf 7315742795)) (node (lf 3473761) (lf 7748524331441874059332) (lf 3473761) (lf 3473761))) (node (node (lf 11342766217) (lf 927847081589604376) (lf 11342766217) (lf 11342766217)) (node (lf 7583965201) (lf 972882532268441612) (lf 7583965201) (lf 7583965201)) (node (lf 16980549875) (lf 8707664920497642422284) (lf 16980549875) (lf 16980549875)) (lf 95668450738200))) (node (node (node (lf 5033517067) (lf 1080966176089964602) (lf 5033517067) (lf 5033517067)) (node (lf 12684927125) (lf 8265105207707556298792) (lf 12684927125) (lf 12684927125)) (node (lf 16644776150) (lf 972875382422962226) (lf 16644776150) (lf 16644776150)) (node (lf 2105535) (lf 7305676355290286866468) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 5637341200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139101174472861) (lf 8265105217603160948794) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 1098993770618060882) (lf 843877) (lf 843877)) (node (lf 3309875) (lf 8707836073776157229098) (lf 3309875) (lf 3309875))) (node (node (lf 2214830097) (lf 1135020364117164048) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 9298240000213807661152) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 846751502105542664) (lf 16980517101) (lf 16980517101)) (node (lf 3252619) (lf 8707809066472044118084) (lf 3252619) (lf 3252619))) (node (node (lf 352269) (lf 138546787287064) (lf 352269) (lf 352269)) (node (lf 1089990970752647314) (lf 882786897200971796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 9002893890470824935436) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 136352529055768)))) (node (node (node (node (lf 1335443) (lf 878307491728326696) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 9150368772665060474908) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 860278799299035172) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 6272640663966070390804) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 1008919577168183374) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 8855301942174068244526) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1004418178241675324) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 8707755005684329529380) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280076) (lf 864783491727163408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 6272523563778688778248) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 1062958370958917688) (lf 3293509) (lf 3293509))) (node (node (lf 11342749829) (lf 864776894657298456) (lf 11342749829) (lf 11342749829)) (node (lf 129757137682572) (lf 105012487913480) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194349) (lf 9003001974662858768392) (lf 16175194349) (lf 16175194349)) (node (lf 3539327) (lf 9002983994349209714758) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074183301) (lf 963877534318641198) (lf 11074183301) (lf 11074183301)) (node (lf 532521) (lf 981870486714220572) (lf 532521) (lf 532521)) (node (lf 9076798002144061571222) (lf 1004421475165995044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 7305793440084505690132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 1008923975214694486) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 9298239972726016966702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 1062957271447494724) (lf 16980386013) (lf 16980386013)) (node (lf 3440913) (lf 7305757421183091310630) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615939732) (lf 1116988373152940048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 9298140911126400680014) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 8707746011679214305340) (lf 3391829) (lf 3391829))) (node (node (lf 8486322024707362447522) (lf 1080959575597105176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 105012756152332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643)) (node (lf 113262784528400) (lf 9003002018643323879512) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 1677795333) (lf 1008913531129298998) (lf 1677795333) (lf 1677795333)) (node (lf 16308986035) (lf 8264925063722461151272) (lf 16308986035) (lf 16308986035)) (node (lf 53332287332377) (lf 882810541734133802) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872510601273245884) (lf 7969939277134040809492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5838659603) (lf 1135030262339436640) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 8265105215404137693238) (lf 68723570860061) (lf 68723570860061)) (node (lf 106389051217826615441096736) (lf 1098989367538212938) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440927) (lf 1098971775351849002) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 963875879145439248) (lf 1269911) (lf 1269911)) (node (lf 5973254153) (lf 8265123247394833252438) (lf 5973254153) (lf 5973254153)) (node (lf 15906726091) (lf 7969759126551875895304) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467))) (node (node (lf 3959808043) (lf 1116998268757737496) (lf 3959808043) (lf 3959808043)) (node (lf 50033618231379) (lf 1004423672578670604) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 972854491232010252) (lf 8121147479) (lf 8121147479)) (lf 107215269134360))) (node (node (node (lf 13624254603) (lf 927848738507571264) (lf 13624254603) (lf 13624254603)) (node (lf 103366039732372) (lf 6863008546213539004462) (lf 103366039732372) (lf 103366039732372)) (node (lf 51133398278219) (lf 107764957872184) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 9002776810074652622884) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 131948911722512) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 7896134310629814681664) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1062968272133914712) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 945853783786258482) (lf 3506487) (lf 3506487))) (node (node (lf 4362346521) (lf 136347495596048) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 107764958093380) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 882780299124572168) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 9002983993249698086980) (lf 3449251) (lf 3449251))) (node (node (lf 7315218469) (lf 1117010363385823256) (lf 7315218469) (lf 7315218469)) (node (lf 64327403610195) (lf 1004411578487455764) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130805) (lf 9002902897670079692812) (lf 16712130805) (lf 16712130805)) (lf 878301993364799516))))))
set_option maxRecDepth 524288 in
private def p25063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e3cb875e8d731e5c35c47498f2e1d22396c7970e591c163cb87048df71e5c37d47658eca1dc2394c7770e511cc63c387308e071e1c38145058f0a1412359c7850d651cce3c287328cdb1e7c33647958f3219b23b1c79d0cd91d863cd866c8ebf1e5433645058ebe1412371c7630a091b863b0850482a71b840a946df8dc6054a36ec6df02a51ae636e8152800b1ae400246b58d6a0012359c6b300090af618082bc857f0c0415f42c186020b02244c4cd091110ae267842a8853133c214442d899e10b21d7c4d1075d0ece26883b286df0c8c1b7437386460dca1b6c32306d90fa619283e889c3132c27044dd8996137226fc4cb09bd3a5e0c38e969ea307547a84037864e00da7f8c4d51fe10c6e0c6831aa087065c8264a678332299a70dc3091c350fe62df83f8a00f0c7c8034ff5861a3fd2113c30d044d08b6186822c878b13641e241e9833207a20f6c19903d907ae0cc81ea892b135424a438386560e0a1dfc4d9077d0ef626c83bc878713641e1429786160a5a14dc30b05350a76185829c87e30cb41f842d186120b42165c30905950b2618482c88387065c0e141c5832e07120f7c19903dd0fce19683f286970ca41a5444389ae110a220c4d7088110fe26b843e852b0c2c14a429986160a627ecc3091fb109a60cd826883e306640f8434986520d221a2c32906890d1e194834687ef0cb41fb443b89ae10ea21ec4d708790c5e1838316862b0c1c18a44f189a613c224ec4d50939126626a8498892f135424b449b89aa126a277c4d309dd13b626984ec89e7134c279434d86520d32753c32d1d4d27460cc90428a3314644e842f783120bda805c30b2015416e07b86cd8eaa08a63bf86cc837b06f40e1853b0451416637f87478eb61d1a37ec77f0df9415e0c48318a0ab1b1c3b9434d80b615041a650538142027401141c18a16005c0e04e9789961a742704e5f8482090c4b24e478d3a117c25780cd14ca1b5474b44199c8e0ffc20c84151c89391e72f840d0812391a72fce5f08423dca1fac32d07e93d460ca85370342001c0e14e9782f20b5c07f811c9d271a5c2678e1507be1d243a587970f1a1d443a1902b028a10aa70bc69708ba12bc532817b0eba047436dc7190db53856082861507be1222272ce171d2638542038e968667132c2724037806e0cca7a0c5370aa1112e232845d089627ea2c4c5890b0e146a576c7550efb1dfc3be4a65899605ec25784e093532bb453289ab054626a2532c2af05522992576c2b1054e0ab44e34a318a6e1532200ce4d1efe10047bc49b19cd63e0c2058fbc87eb16fc1fa429f93620a7a513caed14620b545134e3d9c7a3d442058f4087eb031c1fa4a67865615ac28d49d18a16005c0e142cd86120b324d8c9b105560a8453349b194e60a94569429f93a226c414f89dea0a3003c00b8068a09f00cc06b801300d1413602781c29d4f135426b83f08a7f14fc29d868884a7064c1294aed85b60b845764e1b8c3a0b3270bcea71c2e100c70d4ea7883a102c753504b865a0fd2824c8210fc60aac43f5047806601ba822c3290a6a0d227afcf5f1ece0e9c7b841bf832e14dc0df42cf86120b3a821c56b011207ba115c30d045541061838189062937466e88dc703f237b26e8c20f03ea37427e8c20d1fa140fe113903d8b2a164428d503b94a202344c55039934a023448046b18d6203cc0778da28d63377c0768da686371ac418d50379ab238940778edaa06b00a428f83308e3f1d3c38f46c78e9e1b1a819c2b10b9d1b2638686c8a063010c0d0502f9b2e367c2048d84a05b14dc30b502b88ba1382814c6b109e5409e358818d06310bde17b86a506311a4e3498312a04b185c34f868889eb1ac427a46f38f0a1bca27ac4d3031a13d21fcc0c707f10a3e181828e84cf008c7ee82670531408e01d81a08dab1d4c30cc78d0da9185e30c86170a3506860ca81a08383065c0e05021860e1aac18d501f860e0c6a1e0c4d9014a0f0280ec7150eb31d6c3ac501b861218942c38688a033135418486270d11405e0c6831aa02b16342d150138ca60bea808c093024a04ac0b8500f8262024a806c6330ba1402e2f980eb05314026008800900d5401e291802d08420cc2802c5a10b3e1a22801c40d016e0342800c6e90d8b1d9436245ff8bfe180c3444fff81f23ff62fe8ffb8da21d6c3c04ff98b16168a7fbc15902ae08ac340829a9feb16341154ff38606036c2f082910bfa1bec3cb87789fe3186c24c4fef9fde082c1048d2e9fdf346c1088d5080e701f4049407180e6001c0384fed89a613d27f5c6010c121a22716ce2d04f238ea1e0c59707813fa618682288cbf13642cb83c48cbb1974337865e8e7313641e047278f0a1c9a35bc6b70e713f9e39487770e6d1bc637887870de93f963c386f0844b0c3411246ef8f0a1bba7f1c32706653f863ab86c18ed61b027efc0e501d2008a7eec0e701c6008a18cc30706313f6e26a837707813f66175818906313f5e38287970f113f56105820903e637427e9cea9042236e2757ceaf042236fa7e8c21103ee3b9a7e7c45f08ba111c4ff414182ae057c0a04fcd832e005c28581c49f97106c2018f2c84cb065c284826503893f2633b866f02120b327e2cfc5111e1eec11e88369f8b3f147e3c84b04721f327e2c23b049a1eba7e1c05300ae05c27e0c1870625) (q (ReplayFast.packedGroup 6 0xc2418691338ad602240f851318e8e1d8a897c45908d626124c3c9871202114c4c848ef91de0a8c479512d86160c34894c54100b60712891c5070022071262bc051069531563298c5382720bea628c71f0661313e09c8309060e307e32882fa97730c2c186830715020aa44db4027804e307c5dc8027183e0a9c37b9122989b181c625c5b30bb52fa6184830b018f031c2df8268977307cc6254b8d963e0aa45684027804e00ec1538c4b034207645c68bb917d209dc0fa8c50971b009c01d81a103b22e34627830d0622314413b8be901da08c412288ec8d8f0c2418683070d8d2ee601382a71896313c184830d060e2e3407686c793a6077c4db42a786120c3489340278d8e2ee4894827717d2009c13c8c5704d631346278307225a315481881a118a600d42918b8d054e03b44d54c558d8e44a413b8be91772313c18381d9171a03b405388f28d8f2ee4894827717d2009c13c8c5704d63134627912d0d8e147462a86f703ee312a896c27918ae09dc5f4842118a644ae0218fe2a2532ee462882190402315462586f786120c3484746c78b5202d481982530dee1bcc363876f019e0abc2e7503385460a8489442a78b5202d415382530dee1bcc363876f2066033a153c2a5054e44a606790550b9d449e03e81e8a00300ac0679001031d449629a834a8dd3173c3b286e8a247315410b8bb8a24301047f1510b88b2442a88fc3010c261d7a88ec6fb0e1d446e0cc8197044d42962de90a4a233184c31f51178d5a3fb288ac15f0939189e08a86270931435634890d4a2271aa430544f18d5213c283ac6a320e9444607f8613057d1dae0c6876aa21f1a44251837089e3062c278509585ce077c84a510d8962047a885c0dd0bbe10aa3ccc79909c1442612e82cca20f12ac2548b5ca20b05ec08084a520cf419c270413b855204ea148c2a901b6178414851038422082c6d751019bc2082474250ff88aa27ea87ec45708da2da27e9c46908ce116c4fa444f88d2113a705cfd30416082470550fb81d6110a4ffc18101f1113e233844f13fd1b362ef85fa8277036c36640c5820e04ea061c0c5018605c2756c2111d5943e600489a88d9b1a5c0c0846b0d9943de357901ea1eb1abc80a50f385ea0c5a878c4b909e52d1e08482ce92eb25d41e583d7168d25d64ca83c912e943be3578ff8a1db1884312851aa157018c85550af83da163c85750eb8b2e02941e150cd81c24332874c07d21cf15840f650e587aa0f1c4ba41bb814206ec11550e38062024a867c597219d4386112829d82ce0a7286fc06301f143762b481eea1b7184431f50c5a18a047286cc03300d5435e256818108be4356270900f0c7940463489010a1a7414c11550d1865a0cac24b50cf814a08aa866c5e3051d0dfe1e089d12055044e1bf81130935432e1bb866f0ce6126c864c1610e7142ee80f86710ce642ea863c6db023d431636c8708a18708a436e50c18db618f285fc039012542f60b0849aa17306cc11382250d0242e285dc1b3045642e60b3829aa16f150402d834aa057029481550b58716168a848c18b2121429e18490a6a16700cc72f8022a163403c27050af8ad61ce2837c61b20dd42b6066811a89871a8c261509381fe0b7c84950ab81b603e2854c5ed0d11429e31082cd214b16e434450a3831242863578318a13f19cc115509d8e2a1d64199509b80a201aa84cc75909bd425e258869106e1425607f90938c260b02848c6ad09e5423e2b081eaa11b08246e6508b8d5a3fda388c7710e2142263868488a10f077c1605085821641ba366c3330d9a03e2841c225045616440f7504d8626413407c50819fba0a6a83fc09b076541f6313849ca0f70e0c1ce46db8db61e4a83cc263052941de0f682d0a02340441b844c38316130c2795075897e13ca7fbc18b1fed41ce29a83bca0bb417407a50718216126a245c611091541be1bb849aa0db0ddc1e0506b822a189c24d5069819a0472833c6d5023d41962bb8ff8a0c740741b8506181fe047a82fc57d066e0eca82ec6190d954136368871486cb0cdc1b2503f9cbe01b2816c58d1fd140ae2cb8fe8a05314d42a846d78d821b5a80bc6110911404631f900f8ee21d4a18dc30706353fde26084f29fe71c7c3704fc18ebe1d42749c189203d397e025804d02e138560a9876293530044034479f896213823cec07301260274112479b8b1a089a3ccc70b0eb91e5e01c901084cf0c2c13341bd832e06f23c6c5df1d251e2e186903e8803106420047878d2e40aa3c2c2a91fe51dfe11f8e5e8eef133470a429f93520a7a3b5c4d320511d6e0cb902c8d270bfc349474f8d5e168a3a6c15b1fed138e356901686eb00c4807425183260942191c32306e90dc626584e285230c0c14841b1832206c20d6c191035906be0c881ae835706440d5419d86460dc20c7c18f033909560c982548e330bfc7e0431385fe0c4a198c31f06610f9e19283e687c70c941f143eb864a0faa1f2c32507c9122e266848a876313441d84487899a121a36fc7190dbd1c5e38c87168e171c6438541538eb6054a3a0c75b0e811b663ad86d88e5f1d6c397470d8eb61d32368c75b0da1001638680048ddb1c3437646f98e1a1be239dc74f0e751da63b587688e4b1dac39247458efe1d12391c77f0e451dc63c6878a8e971e343a5473f8f1a1cfa383c78d0e0d) (ReplayFast.packedGroup 6 0x72420a8c0d0812301c293802f004e063c51086e509fe14a4297872717f610bc1a2834b074a004c1f9847d091a300403b83229443149c017831f004e06442d4818f0dca14142ac838d18011c0e32781ff1a151b8e1538309060e2fac20e842118d231bc326c139183d034606882a718b2316c013830b061a0c1c1458a8304622b32068c28501a22fb401386c705162fba068c527005e009c184830703fe193405a86c70516323c32780d08d8f0c24185830d158a077c541464d8a4e00bc013914d18e118de000827e8c570a9c62f451d8e2e1e0a287c2550df21b8a08cc0011852046461240d185f6045c06886c50e3a0cc208ccbb70232143c28e8c37081610245f3827b188d1476287863706120c1c3158be7083a1472315c03902661c7a287c50f1846009c145830906160c1c613827f0502193461b80c10b660fdc363862b18411b1e01c867f02c644d489e849a8c9b009c14585ad0176094c37a8703039a0c4415946378a1e308c013828b06120c2c183864d184e09fc14086370bb230dc5638ad308060b5c6208135144518de6138c2306120c2c13f82810bb22b1c31b82b7173e3082326c64d186e0be4510827b0d8d288614280390e3f030406b464d8812100c62386511881143e2fa86c70072193461180270516143c6238409083630dc62080c12279143e6228637186e100c62081350e3e09ec6138773056e308489b850f0bb51dce184830b060e2b0c56482e514411c7e3288c27054e080c6104637988a19fc33b8163018216cc1fb871f1882126c89a8c210c6e09ec32d463786120c2c13d8c270c6e0adc564471f8b6603041fb84bb0bb51b1e5f3840b083a105c61b8c41189a30ea326c5f50c9a44ec5f3464d98460c24183864d188e106c620813520260a02326cb9f1842009c145830906160c1c13d8c270c570adc1888ac287d311fc1f4411982322eda27ec1ad0a02094a08ccc331846009c14586870cee0c2c08c8c450b46166c56d41199846009c145830b061a2e7c610821d1505000632684fd176e0004623826f184e0a9c0fa8c208003193427e8c2902322edc000914117ce00b4184830b04d202cc5f48c370812169c5c785cf200e1c8436480cf22b23092000cbe9186e10242d3850f226e30843158c4500020e5c1c78c41186201dc2ac847f07d23f9c1b940018a1e44dc6108be9186e10242d3800122922f9c1368c25184e1c7c38e87650d8d1c7e38f8c368d8f2ee42e7462b8a1e44dc610862b17ce09b41018c268c572fa461b84090b4e455c3b985d10c560c2418386330c62309c28ecc53188113f627e826b0a3a09c408c8be90d8e2f1c64882a719851b1e3638bb317e20a9c0fa8bea8d8f1b1c5f08b9317852f8615381f9041e31725c9d00d171f455c3b946c797a6326c15381f518c513f6135827317c6329c15384fc8a3b09cc3268c2f19e614745f0826b194a0a9c0fa8c6c8a3b046428e826b17861bdc0fa8bba8a3b1bdc5f4902304e209ac28e8beb18c6316c0168421016e1b1c06780ed03b22e3a363c6c50e3a401a28ec51d03ea31f228ed02303ea2fc464d802d0842169c05b8bf1004e0c2c186821d03b22e4c07686c7206626ca08cc64d0232148c28e8c2919e732f413586f71922330e0fa8c5e823319345f483090616330c28f8c2f0b6a09a41398275016630dc08c8be6985f311c68a826b0dee329c27ec1f518dd0466205802d0a3e13ec27e802703220c2418585b504d2004c1378273184e2edc6228c25173e308408c86c30e660f9c213838f186201dc3598049224a30ba08cc0cf01a203c408c8c3b22aa3102661cc2904e6330a326c64d0a4e14942908bc7198632f41378b9f228532160179153031d1c7e20483308dd701ac0ed464da29e00bc8a38be9004e32140e58cf3180e193460c8409225919365f48c07004e072c01785b504de063c5f886eb0e3e0cc41fe8403181a304c30385db0c9a085460b4cf3804e32140e5914f005e2fa40c786eb0e3e401c8ad84170816107467b8ce919de16d430385db04de193464d821519e5456e013802f22994566185830705520abc5664c85a29e451c8a98c84a2af1c7c8034c8597de00bc5f48c85081644b28aac64d0c0e176a8a9c1c9004d453e8a78bc6a01b10342d3900ca29f0a9c0f98c5ea28f4504287826d228e2f1c648913703f6317a8a3c027005e451c3ba86ed0392063a8a3c02f04ea2fa4013914717a62f8c5df84092299451e13691410a1e169405f827517d200e48a39137229e17440f98c5d0c6a44f4634515185460abc4d94bb9804e0c4410e8bb8a29f329c0fd8c6ea26f0c241869136a29b072c89651478072451c01c8409083644f4677514799ee100c89e8d10a25b31440c74cc78812173a628cc510dd52e7e184830d0ac244da5ccc07508fe0dca54fc233048a2a7a0dfc965046224f2013c02706160c3429b81c5000e3f8c5cc802706160c340df81d5228e30a25cccb9f1732009a5cfc027225a0d4c1ae8cc697330c2c18681bf03ae44b45cc834f173d451e0f9914718bd452e303854a989b09fc14286511899452605a80b718462fa461b514786120c2c186912383d6448c0f45145850204dc06b514398be07ec648514186120c2c05f8268a27f3fec07b513d826a035a89dc40b0842107461b8c47188216cc89cc64d0bb544de03e81f0a26b))) (q (ReplayFast.packedGroup 6 0x3fee07c8ffb0bf542ae05780f8a13b03ac14d509786a637f23c2c6950f093f86017818e9f2325cc6ca8f6f06a63e42776c18508ce0ccc774cfe10161140e29785029abb3ba477683531ab9421617481ea9f3b05e417286929ebb040486390da9b23050c6ce8d9106a2361a0a1c1431eba0d647be414386a60d7c7ce41218242050c091506f8292047282fc4b118b21b540915059848e09244ae5055848e09244b3504d83f239c27f9c2c305092af655e8233132906fe0df8247049208d44994dbd9fe636f281ac17f2099113e22790fd141140ce55f8233132d04a603d8128a03b04e41cc501397ce0bac0394bb397663a62748c04d08852ece1088db294e3084474f49299252092411a824312311dfe538877f048e2eca6a5cea3042236da6a3d0131a960d841ad8d469a973a441af8d4aa0273534750835d1d293ff675481f91cf5307e2f08ffd183d36f673e81f71b79345604e8d14a01b07e46a04ff3842207e46d64d8f8d3205fc6c74fe79d4607e473c4e9b8dc60c4a6c1cd4b1d363a42530c1611b060892494ca61125208bc49e4a61846609045304fcf91fe08cc4df4a9f80b210dc1a541bf953e06fa538ca710efe24a2603cc0716b53a9e2358bc29a1719ec3398d0a9d1f178406d8e14825304a40494d499d4e3a3c6a383511a913a3e1ac835f1d1d33be0c38cee9d4f353474a83531d393a6e1a98e9a9c3709b48054d8f8522447418947678d2a1d9a6c1c2c5010a420a67bc17f19ed345603e82249a230cdc2164d0b897e195267bc46b19dd33ce74b901d0e3133be34e909d0e312b4e2338ad3066532de2f085fc994f3fcc8034ca580a24112538c245048229c264dc10905991d9e2f0859d0bfa1df43b347698eae1da42ce4c8f80a20d22642c9d1073931f663e820f041a36f263ecdb104223a3263dcde904223d3263ccc79041e07d47784c799e9a07e47724bb38492247a192c32517652a0e2068a8284cf145413349ff88d227fa35ac68d0d6931c60bd910c98df1a4486b4c1f82fa42aa3c6c4510f191ea611987a8889b14c460f444b889611325f0c4a517c131b6015818e87d3101c1f44c6980520cc2631c4a5220d31061e4905e8f0f132c3c341b783ae3102073c0e7036d317616f911098b7062c8784c5982f6425a62ac4bb20dd314e25e9084989f0c7c81a44e3860e138a38cc69d0e3130be01a8c2e989b081c0f98ee48f5308bc3d44c47801a003c2c44c418c0e3d0261bc5310a661a2235ac45d0d690a3e2f0828e986712e48484c3180fa01e47f44c2f83b20682613c10b0931309661283d507962ce2612c989078e25ba4ffc067054a27fa611c50b0a952d065a0835d06ae3d625a0cd8f069e360a4b9c97318460f2c1eb8b40984725cc4b883c9131d158e2b18382983f156c28d497387aa0f4c1e38972983301540b841b7836e0a6a581c3cb16052b5e1e58ad6982f02bc0558d2c9827364c0538e028fd310ac82c90cc8fcf1f9c3f4851a980f17d487e90fe8d9b11443664b698996133c5b44c0187be12a4730444d9f9e282c7e7844d16d12fee2c7851a97e312d41bb8befa19613cc0aa815909362fb633d873897d716d42ed4be780fa07ba5f1c6730cf619525f0c10117a52f760c283cf221d2f4e0bd811e97a30a8c1508a0a8d9b1a5c3664bcd8b52094a1f4c0b707d12f0e34b91048827104c2038cec977f001c7f14555826642fa294c03500dd095637981930a0a09542aa8528977b01f40f64bb98622207a5dbcb25095a2cfa5d9c0bb0b5a143a5cfc3df164d2b362d6828b04a529162b081ee89072d545ad84a514890f8626b84d515990cfe1f0833f0d65120624184811c292e4e20183fb158632da5c7c5610af12b6e2fb877d0ec12a0e2d38a8320052b4e57685fc959b0fcc0058fe295930f345a94a4789a613545238b57094a2d72563c4d509b22b16044856b07052b0e26984d708e5272e26984d513952a0e82a85d094470a6414d825b144306e428d49cb93de27c425289a2930f135c26a86f08e0716cc75346f181820fca1fcc32d07f11b9e34886428dc71c4c3be85fc8d8f128c51f46b5899612b42e5878715da17ea326c2f11c3518de89789868a530ad40f74503809206ba280c2c303dd13fe23d84fb0d4e1a2227ec10b093913ee23d85e908e5067603a8557033913de7f286b488fb17cc87d440f9fca1b9a1a3c52719090346184830718a9011608c8001004e01146398bc717ea0a9c01580b518be03448a9821d0359078637986e4835b0784372818f09f613dc12986f10359078637786f309f903460008c73004e0a2c63f40458c6e04640008027061600bc29380d1177a2ecc05a81e117762efc14581cb031e1b9437786f304a614042d285ad03622f4c0228049179a0d1c5eb841701e2272a1a3c309061a10bc1a5904b0a0e00640f841e183c22efc013825185161b1a0f0c0b50a4e00bc205841d082e10845e98bdd17ae2f8c2d98bbf004e0a2c0e5818f0dca1bbc379872704a609442818501035a06c40f0804500922f34217834707e20e9423e848d06462f42068c309060e03442078bed083a108463c864d18f5103e06886e309fe107420d8403081e30646038c0d0b66181c2ed864f03fe305a27fc0d10dc613fc2058417084214a46888cef19f616cc30387030bb514a6627828489ff009c6098c4f1832) (q (ReplayFast.packedGroup 6 0x8c429f89630f721eec3cac5890bae16ae2bb8d0a8a7f08c411987b9037e1eec2c485d70222254429f919d121514fe07f82db1c2e257215ec2bd127e091455042bd846608c44b340fd863603f20a9c1530e120af207ed1730a7e46c407e85ab0b1608cc18286730af61a044c987c90f8e25c4346858909a23a4c8cb8911203e25540ab90950c2645ec38389490bc21e522d5c0fd238246c489a40fd8a7e08cc8e091b10ce603f42d5858b0ce63a4c34087a50f4e24342c4901f02ae45ec48482a9078e2bb22d5ce93225d03f629f91c1236211ac34b8181046619cc50b919701fa0aa480f81570b56253c4a184b10f3242522d5c68122f60a648858589049e1f443db8c5d09621e6207ed1970b1608cc2bd8c9b188e260423586970302132c18284b109c21d543a886fd0efa1c1484a87b30f6a250c4a985e120c2026c3af85fb0b56172407e4a17846619cc4cb84b109c20c5c3a882e90e0a42544ab4627865a189c46b453f8ce643cc29f4a13926e090452e45879c2207e470e453fa38246c43398681142e0aa480f8157031214fc509912f0ffa1fec8cc453f8ce60c5c169901f02ae05540b98a1b0a7e2a144978a8b0d2e11ac0469197227603fc53f453f8b0e0b4c343867b0d0a19cc340910b05320a6c29f85bf22f6162419587af093a02344218ea7108d286e1698ab7157e24f434b846b011a0ba489d80ff1525285e8e091b10ce6459454791c3142e450c50d4a178b16450c4838a13237e285a547d1650ce615ec0ba90ab0b16465c547893b15762a945428a910d1a184c26880990606457a547c17509961a5c235831705a62a3c4a0892f126212c430983030bc23f042704a8f88d61a5c0ba808d151e03fc89d8a8b237e2aa289dc4b1227631c2547ca7f151e46fe1e78aeca15705d455b8abf127a2a1c34b846b0962036c270875515da08a485551658ce645948e18c47a286311a8b2c11722ca311e3398681232e46fc80f83172216055c14c917b04d6311c2c4801d238b024c6e2516582ea19cc55b8abf127a1a5c23584b1011a138418b82e90ea6459454951c39d26287264dc697193547062cc9184a37f15940f551738ce643ca64dc46b030212bc64d80cd14ca45cc10687530292186408d51bd88ee13b28ddcb1b048a263a89fd13f0bf946e616e825f12a146de18d88fca36b1a348da4dab841608246d551b582ea119406685cb234146ce1248900a36316348c251af807601ca881d103041e07d476e51039daa07e47844fd183f239ca6e8cfd11ba144068819100a35b19ec3398657072e1962714c20b03e638a212fc2ef04bd326e8b981491c2d097e12f8c9a9c2f033470b51ab85522bb28d4c7df0552215a870c199032e066c87051a78a62153a8d2c32b0731468e0c283cf06651476679849f232105e60bc82e50d2614748c0473f85e6409a371c17f0d320b94371869282230bc42c3867b04be04420d3c0cd02fe0b9425986930e261c5411486d90e7d03f62f080db060a1a340ba86fb0d721d7c148828f01fa069a8d0c0db0bc2454a214c3370851467e0ab843ea33b13142bb8be2a33715dc1cc519381d645ea8a7c10905de464a088d193059604440f64aed8302453c576846b0d2e32da8ccd17b0b11465e33982e9232646560aa8318a327161c33d82cd059e066c12f81ed003a16228c8c5770ca9158e1f685630739463e0e281da8d6b060435a518d8ab615e28c5c10905de095c166510b832e066c14b506f8aca2ef239fd06f01ed1096232910b084a1cfc3a151898e961e528c3cc5d05be03fc86251858a62152a5fdc59317f5460e12f82cca3031a342e585faa2ff0634810517d8366096c14b40e9887e10ec0748348a1770cb4194843a8b7f066c19685bf0a351d3685d81b30e9945ee12d829898831cbc6205179896a13ca8bbc4b5092945d6018806ea2e7117c0c080cd20b629928b8cfdf088142c617483169fcf42c45514ef19de23f9a8b7d15b04662a728b6c3c7152d45ae16c86130b9618f289bd13709bd43fe22090ff087545a604081ec9ffb12740af84429de3082c778460f8c1e3ff24ffc0db13fd459e0c080db2299459630c904aa2c71844080863d0db71b6c08e50b1a1622a82778cef103e63a8a8b0c2e3055e1a4a858c5cb15313bde858911899ef0abc67b460f83e6082c77b41a78c1e069c2874ad38bc22b4a8afc0ff1d1d3f560f98d629b7b3f546de515d83021ad42e5866718dd456e4b19159846224ea8abc8ed046223ca8aac0cd0241454e89f85fa8c87048436d8642a29f11ac34b8332a29b416c26f4a5b94b6453411f822f1265453652d89190462247a52dc241048a08cc52d514984ae402a8a3c18d20e9450e17990a294c7298c119892ca28303842154e7f9a2a420a6dfce7f03ee36fa89ec241131d44ee36a84e0a26f1b545e94dc5a26e36bc0f98dc4a26f08240fb8e70a26b263c1198ab6a25f244c1198a1ca25b07dc6d9512580a20efa88ec235049224fa888c235049224ba886c4b509d9441e4ee824511fd2b9615782a115c944161048e02a1ff03941fb50fd84ae1932830c0db051d412e0bd82db20c1043e24d8495021e412a831c69d20c61c6287dc5df085943c625b849aa1af053c1d9478588da1e125a7c453169d43361ae8f3ea18f178415485fc8ed306041e9869b0ed20cca861d0c301ed) (ReplayFast.packedGroup 6 0x3a4a796c2d3204d3c960b383c288b3037422c90fa9e4305f486f4ef78d3606141ec83329dd317a42204b4785de2d1a772c93f1d4f00f47f14e9b8abe0e0a748cc370a9539867f1839a950b2a147904e5ba16e08ac2cb89329c77446c0119053009e08aa116c197045901b6006801500d938ce25383df1f791ed63a3872f0f69386619583270a2215e41cc4d1183b614dc2a54b0d8a12152a4bec97d048a2c324bec97d12b92656122899492fb091c4be4b0da0b22c3258fd055163d11562ef84551a21384628385789be301b402580510785366e0bb82e7011a3d726ccc55d0af1352e30d8d4b12c219bc8794d938cf619bc2d14d718a86185a6a5c61b046224e269fc5450c2d326e3548fec98bb149c20580b720013136298914a8a730ca429c4a4f895e1284527478d89421e324dbc697136d256634a8958988f186c8784c178d4a43ca609c5ef22f5301e2f7917c97c70aa48304b8d8b0a41fa12fc62104bd143e2f9909c89031334240433f86420cfa0c9c1930a1d2d6e0288e90969f09fc32782849457167c8d349fd9d8a072c74a45398a72146a01ac0350341105e46288d107be22da1fec4010832105c1fe8e62888f111c5ac445f961628ac2528b08888f117c4f9844713f9117e22f8b4e96833a146f081fd1db928b60c0914c944b28945164b1d9c5e38ec2048e3296372c6c210840b1e592c6e78b840d1e1d2c0e5818d371a72102469f4b03960610842058d98960736242068d8095db169c2e84ae982f644da2ebc5d70b112b961108564958338640768e82957336cc1a98db48a4314840c74a2d957228b255dcd4b041638141048d4a938b05ec4e24ab985b62ba2554c195033e008a553c6810a7203a449949b5937226d2552ce610812392254ec42f08e51b9e7e986e713e2118450549b993720abc8d44a9b9dc2356c1ae8ee4944b0b8416a8a24944717643054a21a216288a075d10b01d642748bd8a208db7184c07f863f8db618fa547c445151d26d64da87f688bb0d4c6f841b18b96117425690d4809301240d84a95896641a23cfc68d08d61e7a05ec033017a035a548c7c7111208e442249b78d3226da547c91508952a2e77483708daf1b5c0584a859ae20d4c78b4a7f8bc20a8c4a9494d806201aa477c94d11de0abc1548944929b259c48082a1129929760aa84f2943f062c7f64a1b8b3e4612509ca13143e093450d4a139426263a50fcb1b04722ada50dc23d153925de1e38976942f2c0c4b14a13927608ec4b146e788da1b9a4e9cd4d06ae3a7249acd93126a3c924e7cc171825267e33d86811ff926764cf82a31339271607f91369387274c15189c4937346a415187da936f1a3458e49b591220a84432499b86560c9c1ce499989623bda4b8c6990625256634b86991635254e34c8e9a929f273c15189dc92932b945c649439ef6366c1a98f9a8287050c6ce493f9682364c7b583531f1924d60768e5a926714e41a240e781ce099a48ad0bb22e1112e2258fd3180d24260bd905e9207284c119892291e3249c1e3892091d30e44279405580aa0d223dac5df066e435c21647b39faa35422b2c56503d91e961e389348f3345b454e479584ae19340af82988dcf11a42318b5a8d77006406b4643989a3a2c0fa8e788a7f0584168451d855246d2212c61305ba31ba091c2af0a3903f68d8867301fa0444879812301fa08cc11a88ff23620444481914311d246dc07e812304662404346823511fe46c40888367232e23c21b3c4b1212a14fc38482110db2412a091d1b101fa0444091831b1379048e4768249137e044433990f31386048c8a1899a8247162c4dc83cf011a12c462c87530c32412c8cb89b48223455c1198245136d03f68d8811102460c6c08891b1024603f41b3823323822af421291431229109608891b1024603f41b382331332470455e82331322162c87284248a7f0b9c84a8fd722311096119899118b21d443829095232e25621b3d1b12382044409180fd157a24fc18d91b115822ae41b39143143d0d9e2c58aa7079e02342588c590ea6465c30c904b1529048e33d8673037e0af40918233046225a43dd87b90d1a16241b389632116242c173817512ba033425985cb22c6258425a84f302aa12641f683dd084a257a1b3c23304621ee40df87bb0b1225a433d818108d60d9c48591b912ba12b42e590d50c26453c4a8436788d60604346823104660b9c25884e10ea618643b8895d019a172c09082110dcd048e0df82bd024624cc4a082af05c60d9c49d908b120e24dc28ec465034d0d9e157915d126d048e0df82bd048a2a8c3468123153a422c50a82e7011a0d9c2b78aa31fce2a6406684b30c850d9e8458a150b162a5c04c817d0af60f2c031846d01621afc35d86bd0e461cb430c836707620cbc1b483991532127c8aa4123857a15ec0df858b048a2a5c551868d08d6468c3a887530c3220d441b858909a21a040918a15229e2a3488f85df0bc22a6c8c98a80824705f4173808d0962048c0668a98822346c48b981bf0b160af429f851d048a2a5c41a88370b121e548b7869708d6468c3a986190bae04445468577233a2f8c50a849f011a412a3cac835106e1e5228ec53f236245cc15e81bf0cf619cc3d789330f5a1624157879922b611ac2eb811112620b5428e47998f5a1ebc3ca453fa36245cc15e81bf0466)))) (q (q (ReplayFast.packedGroup 6 0x13340a38127086e139c3b58599017a1fac4f28a0513b20de453685cb0e62281c07588fb139a0f5c53f8a0305a615dc32e40bd8ed60cac26884cd017a234c59e8b1706f21cc434383631ba62dcc1eb898a86c713342688b3d005a05340a38151066a0d041f2854b01ee424436586cf1316294430c872500c60d8c055841b215929b62a985510a6a374a343c2ab054229ec0758ae2817b0cac26884cd017a1a1c35b82a9055e2c045368acf06f217cc0754687805a13341ab806307ca166c15789608b3719ac0a381510cca44fa1f2c41f081a0f946694599888a13345aa89ef16120abc35b806312f1139e21b847a817b019c05e44378106049c195802d09a2133426484cb08de28044658b3916a20de43048437162a0c1c219858b0a92418453c85b7214a402c57082a5190e101464644378106049c26684cb08de10dc4c44491806e44845c48c0906ae10bc5fe44378996020c09384cd08de232c500832b088a00b40a8866507ae018c5b6838b071a2dc431a90350556152453c438d8d4e15dc6b8865487172eac2a48070824f111401684d1099a13240a38151099e132c5978b5f024e2d848488dd30b161ab44c18a49066a13cc0ad89f91696018c06680f50d9e1c941b18409083633c42db83f085630abc03186b6824f133426782b08107133426784cb01060e2c0938b5f09ce04bc1c1cb6105630f5c4c1412f899a133c2688ff9165d049e26884cf099612d41bb8b30817b0ac435b4083870a020c1c58cbf071a2f2424884cd099602f4043846f0a96154c29a8ca906ae2e5c0ec8217185502f60418385071a124405e846f01fa139c85a40bd899a132c5e480ab1311021e2cd8b6c810712442cc812f010605840438383024e11bc56c84cd005a1244093846f0b3204bc041808706ba13041c58383088a10bc1a080bd13de2d5435b854b055e43bc58440bd8842102460480bd1745049e2488599025e020c043838302c2049c21783c30b1610ce26684cb0181049e2488599025e020c043838302c2057c195802d086e0f0c21a834109961334465816309922d4434384210812049c604412f89220cac01684d1099a1324265815702b2056c27488cb167210cc21b83c3086a0d045a884210812302409786868d6f19ac0a381510cca3ffa343c4c7204a11ea21bc681076a110a219c49109a2133426584e91672056421783e387860ee62c580c196da02a61eb8988810712442cc802d09a2133426484cb015210cc060838316722c9400480830982108438f8b7902e10306054842f018205b434383c2818312440548433085e0cac01684cd0992132c0b880830772028c1f188cb16a21084264834f06ba2ff45cd80c121650f8e21784c909ce16dc1fb800b00d60d3c1ae8b9a81530f8c2488599065600b426884cd0992132c1c686b708122e045ea8af111962ce4398837b086e110c7ef8033174602a44c44af1865611bc26086bb0e6a0e0c39884370886059c56cc3c3147f162c8c24437886e0edc0b846b78196127c22284cd029a051c0a8866509962d4423784c1097e27bc5aa8a3f16ae0d7407a86cb0da218643c0811d20d20b7c56c914915e10f8e0168523071a306c20483e30d6e1c74803833100522ed260dc38b071a124401684cd099630245ea8cf50842085c61c8b5108de0d3c1ae8ccb174614d40ec8550976313442668b2489231664016849117612f9639a87311fbe035c22180bf0a6a2f92248c491091a0cac26884c909960e2c25a84bb06ee227c5938b45084210242e58cf5170230245a187310c66182464e8c3704da2f962e0851a976312442468599065600b426884c909960e141c584b509760ddc5bf8cb1197e227c5938b45081a18cc39885cb17ee324c5a1826d0c1217045cccc370a351cd6006801f01ad1aee00486ba8e6314cc2f6851a8b330df401684d1099a132c1bc8b3908de12fc5928559967a172c59f45298076024a191c55f0a3501de26884cd00ee156419144f9868a323c5d3842f17450f96678842f19f90dbe26884cd06dd0f8e26684cf0b4e0f8a1edc07d004501e603c807f0e710db626884cd0aae0db21b7c07506dd00b684d8c1b07b63314016835d06b60d3c5d88d0719b214d40288c57085e33e420583e50d6e1c7419885271892076429443dba136306c01b8bb106ae0d8466c8d070a6a3f8c003803d00860d2c5f28c49085e02a467c83db07ca101c6898391042e345a1edd09b18363f8c0218c49007a2f9426884cb0e7a1cd439b86ed0e621ca41ed85990a9e071c10b8d1718da0e441c384f91a262e6466f43e5899a133c05b83e4a137426c85550c58182008a85bc6ad09d9426e84d90b71761426e019834f2136336285bc35d2157448466242538b5a094a84ec6a5062d418e0c39062a0ff0c2c2f58688983f11b460f506988da431a2a0c05b0a8141862a1851a9ba71ab42c584f302b20f0a6dfcdbf041207cc6e94fc39f8607122a0c5410691417e2f88440a0b30b1c86e4fd78b1a3fd47eb8226a003141c2a84ffd81fe431484941c3802202740e18ff48b6f16ec2db86889fcf17b434485bb08853dde7258f81080e3dda7ebc09d03dd3f56822853500aa016c7fa4fd38a6e070a7cdc5b10b5e1a227c6c17705ce023408f4c8b8c22129c31c40d581a603548294c89991632240b845e78bce179428d4f6b8d56) (q (ReplayFast.packedGroup 6 0x5640b6898907ae2db42c483e50c2e16aa2c4c4d1099a132c59c858909d23f8c01e813d098a0e445b885cb16de1a9c7fc44e989d232c42108c0889d310242744589899a132c4c49121140211ec031854900e22e8c2048b968ab3132c08d80bd099a148626883b916710f9626684cb149a2dc426384b30d9d049e1de83bf0d02059c221411b87ca02f404184cf0996049c290832d0ab216245b588df023516261f280830b1212ec2264589817a2a742904559899e132c39c83bd02c210bc62a8b6a8a43049c1f280bd0106132c248838b0652148439c84e702c2237c30d849c8a43020c1f280bd024e0fd4265852107ae12ec4c9452181060f942c580bd024e0fd426584bb16ed13a62068bf689230fd426784cb09762daa093c0bd08e6020c2748115017a03ac1f28491088a132c1c583290a42139c00688731fc61fbc09384bd1019148605e80eb07ca020c248849f09d204541c58329086a19ec27e852107ae1562290c58b0cf6051c26588d915f629545fd85211411156633d814709961f1c488895517f623f4290c5c1019a187a274c083017a0f94265832d08e610bc1f683bd0b162fec271c7c707ae236224bc3bd0b1626141eb8b6689230fd454e844d877a0efc33d90bc87eb125424b867b21910f9607580bd010600b426884cf09962cc444f88a107ea2d142e58b430bd211341f28495092e0e340af853508850f9601684cf0996134405e8b3101d60fd45a285cb168611344f38083088a0f741f684e3006e124420f83e506ae2eaa271c4d1099641ac57788a1113e049c51b90710c4641844b941278966049a226c4d1099602f42678b3101d60fd45a289e71142227c04184450992127c22683ed091e138c25e8a37024e2bbc18489730b1213fa093c0cd024d138e22683dd09a2132c05e84cf166203ac4f384bd146e0334248444d893e134426580bd01d60fd45a289e7010611140a38665097a28dc066811515de0b7c36d81271ffa0e4c7f18041040a2ed208ac11520f9049e0a6814702a2199416f86db023a049c82e43f5817a020c25d861b092a126c0b184cf0996134459883ed0862186c450889f099211ec3048655089a1a221b6c4bb09290ac626681a789962d42075c0bd099a132c5a880bd09a2132c5938083017a03ac26581a7077a0ca445984e6834f162c05e84cb16b20f5c4bd411b87da2fea075c0bd099e132c5a640bd8106134426780bd0236069c0758bf11645069e07a84d1099e04be5f88b3681d703ac354811b18b602f4041844509a2133c097815502ae0564274818d0936125c33c867b07ea1ce414c89e314662bfc56a82a1034d04be08d80eb0d5245e2093c35d00be019c6558bf719260db413b872b18561bb4290411b81d61aa405e80830cd21344266814d028e19942678b2f169627e41e08ab1024e130424f84e9097e29245b280cd02362c44172863f0ade04bc11d8b60823713340a384cf06320ba41698af503be3ff207ac6a30c6503ae05e802d01d612d426684cf16c612fc5a585cb16c903ae05e812701062fbc3b580bd088a13442678b3515fe278c15786b700c625b205ec083088a00b423780bd05621a1c07a811b06c6138c611854b0a0e03ac4ba44e3805a11bc05e844501060ac434380f502360d8c26890910d5a13cc0aa90d10936125c31183dd085e03ac4f58a3b16920334259849119720d3c669411b8e720ef40ac834109e61ab42a540f5805a1114041846f017a0ac4266849f096a130407a85cb0ab2281c52980cd0b360abc2718b1881eb13340a6814702a22814528898b019a018c07a86cb0c3240ec08d468788de03f22acc02d099a172c5ba83d713190d8e26884cd0ab10ac626484bf20ea1dac0ac8363056228fc39c42b189a213344b78b3d13ca0ac45804633896e2974623461f849e461a273c3bd0e7210bc1a08161071a12721c5c99f077902f605e84e9099a0e2c25a90f7086f25e41eb8b52871b187c311851a871702f423784b50b3102f623784d10ed6166405e8bf1165502f6222846f0ed616642688bf1086d020e26884cf09ce02f41bb8083071a0e2c59a84cb16621dac57f8445005a19ac264814706c62cdc4f182af0d6e254c1ae863319720e1c686438b899e13444f1896d07ae018c1c58b32871b133c26584d1017a0ddc2738b311132020c195802d0d0e1aa45918c5b12da28cc1eb84b316660e3459b4687899e13442658b310ed62bfc222866b0992051c59a836313c62cdc157863512a51976157859a89cf02f41bb8083005a134426484e70cba11bc1b18b2b16921a1c20d8405083e12cc3188491147632fc6198e110a951a1e27384d1017a0ddc32e846f114e2cac1be8083005a13245c2868719e2124c35689748cbb139c05e837706fa020c01684d10992132c44f8b430c122c9c32e8b8509261b3e67886878812103465c91211829124e19584928cbb134426580bd06ee139c5a18b270c12227c1be832b005a132420d8405083e12445bf8cb10927124c1f68b9889cf139c2fa847a8b571a8434444e7817a0ddc1be808306561114268876b01d610de57e89e1055e1adc031896a81d713242fa83630ed600b426885cb01d62c1c15786b70b360d5c1f24363a0ea1a8c30d815b23223a42075c4d1099227b43f090750d46186c398815b0d1216ac74840bd81060cac222802d09a2) (ReplayFast.packedGroup 6 0x21ca0d2c607003d04be28b85da80ef2fc403b40bd896602f2061c4b305be02f68608a9480ef00b403b80bd0e720efc2c5812f0185062e7f1800d0a3504be23791848187163c26684cb119614e205ec02d00ee02f451f83c3068200b41e18435018601dc05e801f099a132409786890ace0cac2a58a670bb6146c8a3902d1a96210411c8884825f056c279854b22723fe2061c02d00ee11ec05ec32b099a132c23788cb01860f0c1a080bc8187232c1958bfa80ef007c2ea801f099201dc51f8f9a80ef16cc2da85a5099a133c0138b8116f602ec1f5873d16fa1be4566402d803e133426784cb005a04bc340858f0b2e062c2d285b50b66030c21f83b502ae3fb4500846319ba33ac63b80bb07d61cdc394807706de319c5de8bd883171a0485d858f21fe0d0c0c58fe3001a14e20c5c18b17f504be00f84c90e720f0c0218341068604bc0c5832b0179062e006806b076d04be1958fe3001a02f2041c32b064500b60168fda80873e6c2d985af02d210fa016c01f008616cc34090bb0b1e164c016851a80871a040d280c2805b162c2658bf109c5007e041801f0086443400f8043096a04bc041801f00860f8c356866f005a134427781550936062c59483d712d504be041801f008604bc33883e31fc612d400384ef02ae411422043798a1214341a0809e825f010c00f84d1099e04bc1bc86a917e22cd21bcc0830086443400f412f8086007c041802d09a2133c1bc83e50b9604bc2768fed096e05647ed8b36825f00b41f285cb0086007c26884cf0d4604ba1f2c4d1099e2c8c1f1c04317e2007a1bcc043003e020c339910c8317062c20a841107fe32e42468cb0831732d4204841b19d6123467e40438106010c074c06d006e03a41aa8361173503a66678357174d010e29a84cb09a2010c2678b31010600b41a48007031603a42f48b43099613445938fe308c233ac2048cb483170d240038c8f01060f747f1837909f20d7465a409f97f60ef41e1838102ce417c28d40438316007c1f183ed065a020c021806d1fc60ddc0068bfb077901b60368cb5069e333a036c35506b632a2021c01f06ee0f8c1a0818b003e0fb4196808300da00dc7f1800d007a010c5fd838d0e72058424d8391013e0d845ec8c3d042e340204fcb871716085c5d7406d87820f8c1a0818b0872007c19680830996027c1ad837907ca1ce40ac83f116fe132403686e6813f0f041f183430682062c21c801f07de0cb404184c909962e0c65a835d174e0f9439c8159013e0fcc87b8a91071a008c8028031073901b635385490d1201b41c643f389960fc62a5902114250f96339858b0c1646121f1c01f01060ddc1f283e30a6a315c1db43e3803e0ddc1f183e5899e132c24b43e38a6a2efc1a5418b803e0ddc0c543b786f232d41ae8ba686f30d841ad8b968317133c265818b003e020c016849106f212740b087390d0219cc5a685cb0c162da21bcc01f099e132c0c588bf118219ec839838c86c7057c0b38bed0939062e00f80830186062c34081a58cf60ed488a843e8317007c0c581671fb5062e04180c3003e10fc33c8fdb01d705841db849c818710f421d81670d020f0a00fc02d0106007c06180ea82370aa460f40eb899a132c5a88a0108c633ac204840d196a448460740c3810613340a6814702a2133c27a80eb01862c445b2811b16c6326c0c589f9130629245a58463019a018c172905d1529046e26784cd01d6030c5b2802d0b962d2a061c0eb003e020c016811b01860ca40d2836306820f942a591170d5a162c0ab818b09da1ce421f837906f60e1433c873109d200345f241a5993617a48cf411b8236020c00f843f02ae3fb43568c9b087603ac01684330349046e04184d1099a19c43408fed02b2046c39c8b248237020c00f86711fda055c21e83290be217a42f680eb023600b21dcc2af08da166a08dc4cd034a22bc05e40eb81061a8c25f84ec818713d426884cd0186055c0ac818b08823ba434083c3164a2c0459e89e5146a0334232865c8187326c7f686710ce61a8c2208f250349007e0758083005a133400f84ed0d520f8a00fc0eb07ca020c26884cd099213040618fed02b6046c00f89e5146a25bc5928463019a018c6078ba700661c7a00fc58b003d046e08d80eb0106133426783f107722d821f8c083099a133c1eb8983077317a4889411b81d6020c0618fed02b612fc1f2802d099a13240d2811b07ae007c2c583b8803f0cb42db83c30e720fc41fb834106f2007c28d40c381d612fc1f2802d099219cc33b86a909d61ab40d280c307860fcc219c3410a950f96041802d099a056464d8fed07c71ab4351811b07ae0ee65a98b730b962dd20d2c4d1099a0d8c592411b92f2262c2e5898c81d7134426684cb167203ac052898904662aca075c4d1099a132c59c811b0e72133c5af80eb08720d04465832d010600b426483790a3616ec21983b916de1a9c2a4868920fe29e4186802715c2069455943b9899a132c5a884c90b9611845b88b830d4216da08dc4cd09961482075c4cb099a134459c832d07c6132c26688cb09a22ce42678b5f0106059c82f84410d0217b41de80bd86f2146a041c4d1099a133c2658083017a046c5af8b3901d610bc1dc83bc81d7020c05e84d1099a132c08d8b391196133c5af88cd01d600b42648127086a0d042ac873902c2))) (q (ReplayFast.packedGroup 6 0xb42688147018628f44d080e5855e03ac3c1871722c1030e021808708de1dac222802d003e19ac26880c313c22cb415786e28187170c335866909a205340a381510cca028c4f682e5024612cc4e48ca304de402a051c18b0145020e26480430d46021c060907502aa020c218832301ea0cac016801f09a2039407480c3100a24342eb83d7147103a6016801f09a222544b585d707ae2ca2072c02d003e13443f088f50bae0f5c4f440c381820334043804320ea0554041815b01ea0df4351846f005a134426484930772229a060c087003e181c23b40a98a6a0d12051cb2d16922c1c157806c810f010c00f80a9096a028c27784ed02aa1aa462580868153007c021802d0cd21344266814d028e19940548b2509ea2c042e184bf09822cfc51a818b13c902a6268802d099a010c27a8b0109da1ab44b7824d1675028e35184b709d9021e24c866f09d9020e25b8ff08087021c0418042810f00b4043809f9fc6001c822408781d2020e0d2847a80db033423291528083010406b4043805a0edc652806c805b00b404180430cee19cc337801f0992432c32485ff0bb5020e016809f099613340168083010e28041578b150d5e0302043c0a3005a133426580a901862dc43508086818702a404180eb0f061c5c3bc86fb014600b433784cd028e054426580e5162a030c4b840e5805a133426586af0ae22db2054c08301d6028c016801f0b8619a426681510cca132c07280a916d9039635086af16e2039458a40eb803e170c33586650bf1039633787790ef61bec3b8863b01870b4c17282d9149a2be47e4918b049e0a3c57040a9899a132c05440a3805a027e35180830bea010c2ed801e8107020c01686770ce619bc00f84cd0992132c2ff8b6e8107010c016801f0d521a8c2ed40778c7a1c444b84043805a010c35686a91619010e021801f0b66145c28a802d0cee19cc33884cd099e132c5af8077087e057c0ab816701ca280439c837b0106133426484cb16a2118c6758ba7006e42cc65a840b181d020e26684cb00c6262203bc02d003e181423d4043803e16cc01686730cde0ddc1de80eb0e7100b600f802d008601dc04185b10b6616bc04f812705620d8c075843f0e72162c626409f808600b426684cb06ee2d42041c077008600b426580830146027c4598bfb06ee139a04fc0770106028c021802d0992132c459809e81470cb419583290715027e5fd8379013e0e3428d83810e7205b406186888107010c266802d034d01de02184cf099600b45a64043810601dc016801f099a1324021846f17e212fc21b810f060e06da021cbf100ee3fb40ab802d003e133426484370b1612fc02180a30bb5043e237859880ef00b4266807717e225e203bc08309da11bc222876b005a007c2e1866b099a051c0a8866517e22c244f78b5500c601da041c02d099a133c5f88b4a80ef0abc7fd402d80ee00b404185f5237a043c25f8082821f133c087802d010613345f88b64821f020c5f8810e82470a8c0bc410f803e01dc2fa85db17d6020c01684cd0992133c7fb810f02463fb422281b91f36162c1c141b98cd6133426783070616009c5bd8b1115ba0a2c0bc40bd9e5a02f2091c4cd099e0634588812313f1043e26684cf17e22922041c0770bea00b400f8083021e06e215fc5db0b6216cc61341b9899e132c2668b5f06ee312c1fa410f80ee17d400f8083005a133c2658b6b099a2d7c2e18669029a051c33285db0b660ddc25e811514962bdc16f80bd13f5020e26684cb099e00b45af801f0976133426584cf16be186c1bb810f0b660fd203bc083099600b426789fb005a020c5b4801f099e132c03b8a4b117e23042668b5f0b8619a4264814d028e19942ec85d51ed62dac5fd8b1306820dbc80c8af7070a1e243c987050e2e0afc349824f05560a8453b8adf20fe0a5c0dc838c870b18f431d849f0ade0ddc1cc8ea7073d0dbe33c8c528683133c26582e316d501de26784cb0b8619a40a681470cca176403b8b6a81072fc404143238c3612dc344815b09e5062e17280bc810700b426684cf16c627e423181a5143e29244c180cd07ae018c6078b61174e1524827407785ce02f2016c01f099a1324016815902ce05b403b808303163fb423784f313160f5c25f8b73036f162c7cd85da8317007c26684c9099626245b783d716da162c7cd8607014717a421f83f700163f8c2c583b70a9237c2041c077005a020c0b684c9003e1334265898907ae2db42c58f9b0bea41942ed40838bea00b40ac801f09e6062c0418385097e312c0934083831600b40ac84f3093e3fb422285f5014605b40b3801f0b8619ac33285f70f021d041918083069e2e6c0db894d0a1e2f3c640901f015623ba041c5c30992108c5cb83dd00d6110c093800d0cf216bc2f880831ff23a42191c35d06ae32a20c5c02d02b23fb427985f502da007c26483bb086a3e6c34486450bb5030e33c843901d501de03b802d02c231540b684c9003e3e6c2ed807706ee0ef41a08329005a058462a816d0992007c7cd80a302ce19a40a681470cca132c2f490190d12188c0c580c3087e123c1cd894d076d030e1a0832917e20ddc2e1842f07ea12f4061851a80ef00b40b3801f0d020eec22086070d0200b40b383bb0886007c2d9816118aa176a016c02d00ee11ec0d2802c8187237c3f7880d0186) (q (ReplayFast.packedGroup 6 0x10241f743f387da0f941f8c515064e0cb42ed847b1f6e3dec2048fbe87df3e5c1a78fae87db116c23187f087d715dc19391a487cb042c193832b07ca2334253919b11c10f9608584ad0942235c3e2824505ee221a1edc3db076d0f8e2c583bc87b7008400780d70fa6005c193800f0f4e01ac1ed43dd876e008400b8327001e422c3d3806b0fa6035c1edc06307b60f746c2840b1a750f7620384031a6d0f6e193832d1a72365c20e8d808217042c86843c3864e0ca479e8f4506a635e21ddc7bb046620da1dbc3b710110ee6194832b0af615f41e28896876f0edc1c28880876f428c3e08249116d0e06194832b012e02641c043b5a11638621cfc67309e509d6326861d04ea19621c5c24f04ae2f8c42d4385848a1f021c1c85b08fa22b21c0c8970cbe20f21bec5eb0532055c8104107820e034c09f437b85b206c21bcc25702990dde2db83f686e715e46de436f896205ec80843478a7a17a462b433f8ab6157434441a983520c62197c2e1122d0c7e81e851b0ac23fa217ec967047e24aa138c48d098d09462e9851a84332c7c82a8994842f0664028832900620f6a109c5e9087d080e1158ff5231905b62b0816c83fb258c228895e83530564115419d9d76087476d416d948a07ac040822a82d315845f3411f860617843b1410385a6081c63e40d18066033e02780b783ae01ba05ac2a908da1d9a014c0ff05be047a002c4ab1eb90006000810f000a2f5c1538c6503f20e5467f400583ee319437b821119fd00060028cff0dee31940fb800519fe1bdc632800103ea3282000c32f000231d4014800519fe1bdc632802702d205b40ad816304f209dc6828c0d191210841284029865e00a405a80b704f6011205bc00519fe1bdc63281fd187502d661d8ca1042630ec650800519fe0c3405a8bd6805330ec6828029187600bc293800519fe2f5c05b8ca101a233ec1a3841b18a102de0028cff061a02d687481fb18c900a60028cff0dee07f46324005805231940028d05016a30ec1018279194102d601481ff18c900a60148ca1054e08645eb4029800a34141538bd7042e09e461d4005800a30ec0148c65054e085c5eb4029800a07fc61d4005800a10246748be918ea1084606841b19f6170c2b7802702d219fc0b6867702b6058c13b8657194200a45eb82a7026a319415b8c8905161dca014c0050842303413b82191941001628f831f06120c340fc8c652266336c2ab82a717ae00a462780750e361c8438e87270d921d941b9819d074a001460687330aae009c0c88b8305fa02d463a8be919d2169c05b83e715da121419f85050b9e033c2ef84590c5e14ac89840b58de606442d480b50a0a1acc0d48bcc800b009c0c88b8305fa085c61d827118ea16a4282852f0a5a14ac6668ca5174a011c00280bb0206173c2e8868d0c5a18c48448762869b0d348d98a0c86c7135c854434d869a1a842bb9014869b0d344ef824512010d36480834d141609245068363228626921b1c3d5141e045c62c86d5141e269425890390d5e412c85889d4869b240418d824513bd0d0638284b101fe424c16f9119040a31c2191c1d7143608aa15fc94914190ac601990c4851f0c0c06d86de84b3057c166418d91ee063412089ac831b06344fa82590a9227ca137c6ab062d096612488f6831b23dc0c6824913e5063612c88f7036e268c04685f502ee0ac44f08099031a08cc05889bb00ba0c6c23d86e71faa3b94701418d84b206dc4d188f702ee1af436086190eae063414789f0831b23dc0db89a3031a1dac83a849f096a09bc4fb42b186361abc47b81b7134627c434b8233137641b47fc89ef0ade15dc6318d9b13ed0a3e34b85f50dce0cca137c9ef02023e3212cc8f706360f544f842538d5e0c5a116c621230506e6708854c836f0bcc82041af801207a20d6cb1b163906ae05d8252834f151c28d41a59e223ca42058e348317141c2a640c181823d620bcc5070a9505460cc822c829b17ac14c414784b20a52091c4f7035d043e0878cbd042207e43158bc6821f043c37b8cc2800706b437280030dde06aa087c123172a324437b810f18be009c185830d03ee07cc0008c2918e609dc5fa8c7f01da0a2c4d941238dee317c61781f31851043e013821d18bd03ae35385a281d3181c2a840c399ca030c62180a919aa0d5c6178bac81cb181c23840a989ae136405440c3818607cc63540c38d0a05bc26b84d9018608245ef90e904560e541a68cbb19ca0d3c66a40c38416343a060cf9f08123e5205ec4b102f64352051c4a70eed021e0ab901e8107198c33083df08561224036c74b0e85010e18685950d1100b60bd9066803f133c3328151028e053426684d10cd219ac00f85c3005a010c0438083165e2ec423789e5167a028c51a806d055e2c043b580bd204e194459f40a389a2020c01684cd0086028c39f8b008147010c04384cf099a00b42688083165e11bc2618b3f167a27940a380e48107010c25a876b010e00b400f85c30cd613440a381510cca0304237808313ae2c1457e80a3145201b406682a91596402c8a4826f04ea2b9c16d8bf28147010c25a8087018211bc051801e8107010c04380c108de12d400f80830147130c15f40838086021c060846f096a1dac016801f0b8619ac33484d1029a051c0a886650106030c5958a3b014627aa061c043096a) (ReplayFast.packedGroup 6 0x10f41968e6f1d92149c0d581e11fc10346144828b031e00a412280d10f55063e21e801d0a223f340f68e6f03e63ae2068c28b0092034421e83fd065a0a8418881d71d9639bc7648ec118ba09ec710404987fa0c9c024828905163b140eb851880930c9c0c7832d1ee60ca47ac83fd03561bd47f280491d8a075c21a418f864e10f40e88e9481a3063c06881cb0847070411f8028839703442d4843d064e0cb44fe852308460a2c0e58ea503561be43ba8cc6884710f40e88e6e81a3063c2d485c3049e10f4196882b050a1164211852301a239bc7648fe108121ba2068c0d107f9108e1fe83270845116612781a30516206c21fc5eb052d063e1fe832706520cb40e3818f1eb23dcc0eb8ec5051610e621c81aa831f071c2d4843d07fa148c0c784090b9e1dbc3ba86f30dda06ac1458fe103ae39ba0c7c1c7087a0ff4194832d1f2a3a9401781d7031e3b24372828b0dde012221ecc2f07f910ee014883c88731bd47f28048886f142c2a84435a0a20ff2090c12102ee1b5a218c41707ae1f0a211c0d11d89105603583fc88231a4489d43fd864e0ca449f43f5904a0cdc410425984ae0a5c14a867904b10f8e33c866f0c150eee34f8a22809314bc024436f864e0cb420c8f7f040b399c2058fb8829711f4463411f90ce11f446440fb840a424a07cc44507f902c601483ba80cb0ca419583e2805303ec1fa802900ca047c0db82491021019600e85110b1a094c87b82e902b20dba014c0fb07ea105408f83db063600a40328241105101960468177093e02c404c83cf01f2019403187d481f32a2c1208691105902c612088208053108c18d811f011a045c00e800f012605dc24f83db0e9a02c401488ab0fc60b9c34883d500c611a489d814b151502c6450885f0fe2104404c8017064e003c194806b0796018c69380b11a520d4435f82290a9203e415488dc805305dc21882e70132023424f832b065a0f3c3488c5915161d4c30c802917c2018c219c7ed022a1f72218c74d0636219c47087f9079e1524473869705522b4a211c117003a003c04985110af2266a20acc1701f51046194832d01b603741b8c85f08fa230208fc11f06361f2208fc11f0f9a1abc00e851106e207bc8168159203d0dc608f87cd05d2094a08fc1b70f4e05ec1ed87bf093e1a6c1e683710ea6186408f87cf0d5610543db841105a60c5a208c32d065604543e2810102f6127c208441582f6127c07f82db082304743e080cd0f450d063d8847d0f85047e08f87b706021a6c24f81b70f4e05ec1ed87bf079a0dc43a987710c321d643a8857d09a2090c3d5874d0f620d042f087d10ec612ec30a87c4823f1a6c24f81b70f4e05ec1ed87bf079a0dc43ac857d09a2104412187ab0e9a047c3d84411865a0cac08a87c5093e18443e886a505da10448ca90fc88231ec434d817b06e21d543be87a308d6431a1fbc69708ce13721fac0fb036e0fda1eec57116810f0e472887d1156235c47387f910ce15f434a8301020a134404c861502fa3a3a1d0c1550cde0c621b7c1ef1fd10d961b284b3096222d21b2c809095a203a0a0c5e9217503ee1fa841111160cac19383650f760f6c43f83cf01f610c41d0808b003a003c1968093022e042c443836f112622040a084a102660f0c7bb8e6908163eea1e1c3cf030a026426f87570d8202c4107805d05f20f0a1b7c10b110e022c1ed887f079e061404c8691094618445458065103e1524448836f041e06c4440436f864e0ca47d083531f0103ee0c28327065a15bc2bb88930d220dbc3a9877101f6200c08588870946184431c8f6d1f5e102444040fb896203ea1b7cc59221e0f721b2c3db10fe1eec1fa841111160f3c0c2849f06ca15bc2bb88930d220dc43a9877101f6200c21188910a92105207dc1850d220dc43a9861906560cb41738f8d1b360dbc07d88870c1a1272211c4bd110e22042e58c8a86cb127c1ed887f0f760fd4208888b079e061404c8423098a12f4449888711021a4488786110eaa08a4391843315160d94448820d03610d961b284348867108c1fa87bb0866019421ac549103d10ce26288930822222c3dd818507b621fc1e784bd110e443c3a987710c221a4444088910b9606c41078c8a8847127c211436588620f6c43f8329065a0d94441847d10ae27fc3ef443188b62202211c80307b621fc3dd83f50822222c1e7818501320074193800f06520cac1968093011a10542a488910d2e3bb41b887530c32412c4348115110e2f8410790971be910563dd8241103d10463dd86ad07fe405425f8893096a221c308908b10060404440849f00420c9c007856f072e0b9c0468f8d0da61b643a487910912190406b840d081236921ffd08b07ef0074193800f0656024c1cd43f5911e09243dd43f38972042a1f6c5e908de42ea1b6c32b065a186c1b643e5897a042a1edc59707b50f76443810b10050f6e194832b014a0f120e7c327065a3c4c79584091e6905061ee83b707b6428c1f283eb02820fb428a8017064e003c194832d08e63edc7bd8943081201bc7df85490bb505061f583e506520cb423e83f30bd242ec221815f02ae050409f8607039d0fbe194832b0b160f120e7c017064e0ca419681cf07de3e8c1a98549208e40ba0e7c327065a3cf41fa902f0a9214647898ec7039e2ee21fac0170a9245d21f7c329065a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c2048ed0819702f41fb82d70162037404188e102f602dc34b830111760d9427087510eba1c5c147860d06560cb430a88d7093a055406582d30629032e05e83f701ba0c0445d8365010623840bd80b70d2e13843a9861906520cb423e80ff0a2a176c08e80cb08e20dba16bc3f7017a020c47088bb1c8e1fe2147c7050d2e132c15980ff06021d7c0bb885300520b5c38c82a305820ab443381dd217220b20bbc5850afe22ac03288e48107037418083f7017a22ec1b280ff016e0ca4196828f02ee199434a869911ca00a403283ff10a622ac25a809b11ae020c464847d10ce1fe4154833b02ea03348614083816e0e04041428f86560cb4306861522ee235a0bbc0dd06020fdc05e88bb06ca0acc194832b065a05dc45583db00ca2fc442988e5024e10dc46b857f097623220bbc0dd06020fdc05e88bb06ca0acc0bb88e507fe12d446b828f10a600a412287d0851f134407f830106520cb42c2809b0cda1d8c3868777119211f443387f902ea0a3a0bbc3f7017a1f4426880dd07ee02f415983010afa03fc0bb80991c2a0e0619d87f886cb0acc05b832906560cb424f84a9095e235c47090d1092a2fc41ff815f0cf2183445587d111ca110c268857d07a21a5446487b50ec502f608b830101ba0ca4195832d0c261a3405e849f06ca12ac25983ff11620db43e088b721a212545f8815f02c219e444b83810772110c2688763188222b205ec0bd098620f41c28028898703fc84a87090db23e343e040bd85be03743468613022e14541fb85db056a02dc0108327001e0cb42e5863d017a1e2438280d71c7a0bec18780290636425442344bba3121dda20ac0b7002e003c23b8414892703743e088b710b6122634a811a86db0374194832d06d90fde611832b064e15dc1cc84c5073a0074007809287e316143af8751078e13721f5c127075d0e0e1ef914086db177c2f08382834b1854266830101ba0ca4195832d0f821e3425087c3068217840d2875f0ea20fdc1e681270f7d06962be857f0f7e0f6c3d740fb8afa161442540d186520cb42ef85e101a1037606e88e304921f3a06ec1a511ba22e405b832b065a037408a836d10f6239c34883eb097a204c0bd8a6505be03fc3a8899922761c1407d43eb834a237406e836d11ce22e425683f081bb23541f581a511ba037445c84a107e302dc1f843eb87d603760d288dd1172235425080651152132c194832d09121314409817b0202124c3a8875d097600a4427830501361fdc06e86b88977069446e88b90942040403288a902f6124c3a986190aee069446e832706560e7404582e117a5124e0d288dd016e124a25cc3a708a9124e26f83cf0f9d12260d288dd117223542508065115202dc28a85db11ce131c30887cf09262f7446387550ea20f7c3a287490912052421444b78d220b8c74b900f21b5125e193832d1ed210847d8449386520cb423e81a511ba22e42508065115202dc3e783cf09260dbc0d2847a8927069446e8865016e032c09b87f722ce428c4da44919cba102472141a58a2a06941ff84bf0bb60694845881300ca22a445c8021064e003c19587f701ae033421c8455091e390c1d38e40891f10241a78e5c88ab0c9c1948e55081238fa21cc32906560cb472b8e59074e393a0d2c455097e069447382e708aa12fc47384b511aa10e40d288e30a220c9c19585790ae20e74045800502ea1fda22ac32706560e6c70c801d001e130c04943d380c61ec21d7c3c707a622920a7c7510e5a1d543a28455066e053c1d742b386520cb42ef82b288b31164246c3d311c91196195832d0ebe447c30881d088c31454288850b06520cb42ef85e10fce11f43ed445b803a003c0498dbc88b30f1c03288aa88af0dc40f080b7039a2b6a224d14301610dc6194832d0bbe17841b844398d1e1a344714437899e133445e4435a1162392219c2af1f39108e195832d08650efe35685a287430ca4196885908fa226a1a0c329065a0d020a5c3bf0f7d037614780dd0296219219dc329065a037406d811e85971a5c05b8329065a17ec36682b38bc2047a12ac329065a20c423e883e83970ca4196882508fa206a0d5c2c907420b2a068c8bd08fa217205bc1cb088a1454288850b016e05040d588ac816f034423080b7118d078617f83050052211a0e8c8cd022a21d20e6c57d0afe22841ed88468397115c22487e4816f02dc0e587e4816f11140a080b70397118c222814108c21fda0d5c4630fcd06962608812833b13043e9418f8afe2292068c8b908da1f9205dc86f022a22f205bc46d117101260f982091b9d000e0248003087a0c9c1968e831e223ca479885270b5a10242e787750dda00bc0e384348093000c02480b704f63c1a05bc43d040e3a0a024c003065a3ca42d680bb087a3a0c1938f110a4e0ca478e83fd003a0c740d28049028222b405b8fe110461b9419d81d70dde095475d819d0a0502de11f822f08750126001832d1e5216b405d843d1d060c9c788852706523c741fe801d063a10dc0e381d71fc23aec372852f03e6095476d4003887a000c02481d1039a39ba024c003038e108a017c5271fc1000e21e801d0a220cb4068800300520acc0f687010de606ac75281f31de5000e02480d10462000c0c783fd002e003c05b4003887a0ca419680031d4a10e474e40038a4e00bc0018fe0831f) (q (ReplayFast.packedGroup 6 0x1232144c5cb093e10341ef81051191073628a85db064e0cb47bc80d1030e0cac1948f5f034a0f7c06e84c1031f063c03281b191560e8445080fb0fc5063e0c783af1141063e194832b065a049c3e1818f11810696194832b065a22742608065024e23343e2818f87b2105a0c3c0d1017a14542ed832706520cac196810b02ee3e0c7af8f7908fe22740c1c0651c3105de06e85cb028b0ed43e883d511c1034605e85150bb60374193832906560cb4068814502ee060c2e588150c4e12a47ba8f5b07be0e9c46481271155060e193832d1f063de423f880b0966189a0bbc5150bb601b406e832710fa21c42e584a71f05051628a85db00da0374193832906560cb408a844d10fa21ac2e58f5e81a302f428a85db01ba0c9c194832d01a23de47ab85cb074e22ac03287d107ae2392068c5150bb601b4193832906560cb40688f5f028a131c08a886b10ea01943db83d910f1051619385150bb6034419583291ebe037425a811d02ee0f7c44e8065028a1f120bbc32706560ca47af889b00ca10c20a2c3d7082d0476194832b065a109c09383a11156201c28e87e281a302f428a85db00da0374010800f06520cac19685cb081a21f408a88d707be232409388ab01ae12e205ec5150bb601b406e8021064e003c195832d01a23d8c7b385cb080a103443e80bd1c82045446b83df1192035c082c329065a11f443380b7098223843fc80cb03020cec154905a81f7178407d40d186520cac19680d108120d3c7c340d18a2a176c194832b069e3e2205ec32706560cb47b28fa908123eb2041c69709b901de193832b065a3d842048fa480db020c0368329065a1054845847d00ee124c3f2407780da020c2608329065a105423e83f301ba02f403b876b016101de309830f05b226e403b818302fe1e8a03bc5cb0d1a02dc18980770e26129c3be80d12301020e010800f01ae020c404851507ee176c06e8327065a1f4c08287ff055206b2082c0830a2a0fdc2ed8809016e0dbc051c329065a11f423b406d80da020c06e80bd101e20240a28029003a0ad428881f10b9614541fb85db00420c9c007832d01463bd4775840b01ae38aa051c08301ba02f44078809028a00a40ef87fc80db02f4036810b020a22d446684a701450416036810b017a020c06e80b7020a0edc45884a302ee216c08e82f30161041608580dd017a14541fb85db056a008400e8511064e0cac19685cb095a05144d88177005209a40f88f011df20adc7a98133073503ee15486b480db127c06e80bd0d1a184c18080b7097a05dc036836d116a216c265811d051200a444b83f1107901b624f84bd00da05dc06e80bd0d1a184c18080b706520cb42e580a30996051401480b1031203ec2ee85e101a2110c418810501b211840c08c6f09c20b4c3a890a10d72218c04b81a481f7051401484bd093e061c07d88430b0a15fc44e806511a1061e26585cb0d1a184c180875f0f120b7431e40fb828a00a4194832b065a061c09380fb031e20e20c3c105028a02c40c4849f0c2601940c382d32141061e2e5868d016e06c431e81850f221d6438684dd09160ea43df41458c26061c1bd411d85b20a8c67940a3817a03742e586130a2a0fdc2ed832906e2233426681050146122c08e88db00ca22840a283ab07523e4a0a2c68d0c260c043af878922d6112208ec5cb0d1a115a051c3710b961a3430983010e921c343c4876322d618f40e680b105a6094c46d406d82ee02f406e80b7028a04744608371119a217c1c1806d0145047605e80dd02ee05142e585150a22142c08e84250fcd051621b80dd017a1a343098301016e0db445a88b1115a216c1448105112e051438a87630b0a20f401482d9051d05de06e80bd0d1a184c18080b706520cb423e843702ee0db445a88b1115a04141448897028a1c2438a87630b0a20f401482d90e320ab4160882303ba42e20a2c7590e8e1c3427084dd091605141d3842c851302dc1ed8065107a1f0445b8ef70afe3f020bbc329065a11f421b80dd017a1a34309851507ee176c180832b0b9605dc4608371119a028c1ef870d1f563e643b183ab039a228403288da82ef02f406e85cb06520cb423e82890d1a184c08e88bd020a0b740d8863d030e1e240148705210e095208ec0dd0f1a02f406e85cb084a1fb205ec329065a02f423e8414817b037418083f71176020c40a80bd10ce047447083f311ae05dc15a908b07861f420bbc4cd056602dc194832b065a0f6c032885311ca05dc34a87630e8e0e0c09388c8823b0ae41fb8083102a02f406e82b311760c0426586970576235c25080cb0ea21d7c16b88ab07b6047216bc58510a60b5401442b987ee020c40a83e505710aee1fb808307ca205215cc3f710ce020c40a80dd0572238446b82bb0d2a10d215dc2bb10a605dc08284cd017a0acc180866d0e16421a15dc2b307b600a445582a305761c3c189817f0ff10aee26680bd06021d7c2be843485730fdc46b84cd10ce020c40a80bd01ba0acc45d83010d2e128406587510eba1d7c08e871700520a3e1518718823b05dc42940cb8d2e02dc22c84dc817b0cac196860d0c2a13f446b40838a2a0fdc2ed82b50602037405b8021003a144407f80bd11760d9404188e10d2e05ec27087510eba1c5c14782d7005207c40658269023a385c3fc411d864e0cb415d82b91d9a) (ReplayFast.packedGroup 6 0x14542ed8021064e003c3fc80d7019a124421c407780ee01b447080dd06520cb420a908b08fa1fe4472886709121f42036c02500da02f405c84b30146030405e80b9093e0ffc0418065003e01b406e8329065a234420a857d08fa108c05a885c817302f401280dd0b9602e2060c0dd0a2a176c00f80250b96129c7da80dd0a2a176c00f80250b9602f40108327001e0cb42608f711f62102c06b8e5c817b020c01280dd0b961a3403b806509a2007c28a85db00da0ca4195832d10ea07841b88115119a322c7c9878908ca0eac7d3408380ee0094036832b065a020c25381d10106127c1ff8c2281470cac196811507e62002041c02501ba172c04180a30173009400f85150bb602e40108327001e0cb47da8f711f62130420580d7091d02ee195832d017502e61948f928147009406e85cb0d1a01dc03284d100da02dc195832d10ea07841b88115119a184431e878f0f121df423291810b0a211c01482af0fe1020e01280dd0b961a3403b806509a2007c28a85db016e0ca419580bd0146020c0f0837110be1fc415491810ef23e9c7c983ab08c9020e28a85db004a03742e580bd05a6020c81380b08107028c172830f01ba26e401285cb0d1a007c28a85db016e0c9c1968fb51ee23ec40ce840b02fe468426087fe80ef14542ed84db01ba1a5c03b80b9004a12b405b801f01061d4c3b880c101960ca4196847d0cce18f431c84750179032e05b80dd003e009405c84ad01061d543be80770d2e17da060c0dd004a02e403680c110aa03ec3ee40c1816e037400f8025017212b404187550efa1d6434b806509a201b406083030bc203ec8c082a30052032c3b186110845032e2c287d881830cb4195811510ba14542ed807701ba1a5c05c8025016e007c25680830ea61dc464586110c7a02f426d847a817301dc06e80b7003e0094196832b00da21f408a88d70942020c3aa877d0596136c19480b910ce11f4060407781ba1a5c26d806509a2009400f806d016e0c9c194832b065a172c2e685c710fa0acc08a88d70942020c3aa87590e8a01dc1b580cb10ce0c0c1c188c901a210242428f5507561d8a068c32d065601b443e8115004a007c28a85db01ba3ebc24b8105098d032e196832b10fa045446b80b7063a0ca423e825711920f7c7c5842b1dfe0cf406f81928183019401285150bb602dc1938329065a23242388337018102e615487f880cb009406e80650b96032c45540658172019461140cb87b6214c03287d1047a239205ec0b7087a085475540b98172009400f806d01ba02dc195832d115621ac4508115095a020c44e87550ea21d143be8749017a0e842ef83df0856052480b40bd8d1a02dc2f085f681730ca4195832d0172049c20a40b9804a007c28a85db00da0374285832b065a22ac43585cb022a3ec444e83df0a96226c845811c804b009444b83db00ca20f43e0823d116d009600f832d065601b443680b90a160ca40128f85066e22b42a5847d0d5a42c44da8f22804b034400f80dd11761a34196832b00da21b408a88b10c2202e405e84cd06da1e8428a85db063a0ca41b580f70b9217140858f8b08fe3e3c2608809023e160c2c283ad0a0a032c41e871b00521f041988c6905ca0094090411f817a0cb4195806d10da04544588611099a0374346836d0ec61d7c397870f171a20f401484330fc9042e05e832d065601b44368115116213341b680dd016e0ca41d583370ebe22b43bc847d0bfa216c15487e481ef02dc1948f9307562b6a068c01f01ba22ec346832d065601b443681151162184405e84cd06da14542ed8327065203441b58f5507561d8437e83390fca3d7c193832d003e3da445d806d10da1e8406e85c9064a0e2c77e40d1864e0cac7b040b981a2007c05b80dd11760cb4195806d10da045445888b50946020c3a887490916184424380b9099a1a341b680bd0ebe160c2c087550efa1e8418e80f70b921714370873b029e0f9a07bc0dd11761a341b680b70bed034645a80b701ba007c45d832d065601b443681151162128c04184cd0d1a1d44308836d017a1d7c2c185810a2a176c19483ab075a034407b847b1f3d03de06e868d0f420c742e485c50a0a1c6c1988c69004a3bb43e040d1864e0ca47aa40cb8b92171465340bd85fe0c1421d401f803e02f444b8065116e0f5c3e040bd87961f0200fc5150bb6034400f80bd01960d3c2058021001e0ca406b8e548197034419480bd0a2a176c09a40bd803e0344010800f06520cb42048421069e035c727401f81960ed4065814501ee042c05e85150bb60374193832906560cb40bb81e1119a0e642538e330ade3ef4460801f024e047a0bbc0cb028a03dc08580bd0a2a176c06e8329065a12b47d18fbd074e060c08fc1b107be227207bc1770197034406e849f0982032c2e58409084223843fc82b3016e0ca4196818106761e1c3aa82290e8a03dc21582a9023d04d619681348197034419485150bb60cb40658135869e3e62065c4bd0982034405e85150bb6037420580cb034a0f7c0c740cb8982127c193832906560e9c66b8e55026a0e742b7801f119a0f3c3e2401f8752007c24283df030e0acc47086971f82032a0c3c01f0d1a322c3c4875f0bc20dc41e7834081a303440c384bd030e034405e80dd064e0ca419681cd0b96235c26088e105123d5c1d388ab00ca))) (q (ReplayFast.packedGroup 6 0x1f5c030884d0552026c0cd81950a26066413f82531d023b5403481ff0af23c22030c0a3105e026c0cd801b032e003435587ad00c2415c3fd8093011a37046ec828b1ba9018603088170f5a065c2a48849014620bc0cd801b0a26003405882f51ed621442bc87fb012615c40468dc30516375a058c19500c2205c2a488490036144c0cc800d05ea3dac428857901260f72030c1c70fae026c00a8195001a02c405a80610f5902d6058809b032e06640f981c91d6502c6051882f0fae0a940ca801b0332003417991c48147066c0cb8087852e0a54338808681370b4c041883303360654140827f00d2214416f87fb1ed604ba034c2f70e69018603480611a89025e04b87fb1ed6213441d85cb05ee214204bc1170b86066c0ca87350509020e0cd819905d206aa03bc00d002a01aa037c92b124a1144493406d8a6e075c8214029859a0b242b48bbc803f106420080f90409007649f801f003a0d6c1a88d8a8043000c310862520c1007e00e8d7d06aa35fa00ec35906c20d7c7aa4017895212cc2578b70801f355475f83531d79000e00182350492091c01487ae8007007c00b8549116e0c9c00f8017003a0cb40378f0f0006181c78b8549035a2c6c202801f0042003c3fa80d700da236c1f683f3082d01be00f80170006181c00e8021064e003c196806f010606b47e581cf00ee07648a24077803a0c9c1948a85081201da036c4db00da218c001801d016e0ca4195832d01b606048a683eb08e5020e00f80170a9222da037c01f002e152445b801f002e152400186010c0e007405b832706520cac1968b1b1f9601bc1f6844311b61fd406c83eb145901be196832b00da008428a8269022a093c431801d016e231420b85e301c21fa2001c01700da007400f80b70a2a0084195832d0282000c13481151e52152420b4003803e17d405b8003003a3bea00bc083002e003c037801d064e0ca46b3809b1ad1020e05a801d064e0d4c1ab8f0c80db020c0368083012e007c194832d08fa02c403281c107b6028a058c16707de0ca4196847d0147414400e832901461f543d583f50161028e00e832904961f0c3d187bf00ce028a05ac01d064e0ca4785835d1e31020e00f8549010502c60318d688107005c007806b012e02c446d8083114a0f6c7e340b181621f32041c3c7012e007405b8cef05aa0b84041887881631fd4194832d08fa00740108327001e22dc03b8063082e359c6b483f308160d3c06b8e3081470cdc6b4409b869e35aa04bc01f01621aac01480970382021c03240978052007c2a4884b04661f3203bc01d064e0ca41968f1b1e1e0d4c6b6406d8a16153a00ec01d00da00a43d182330fb101b600e82450f450096355831704d60df200ec50b003a00940e0806d05560a94058854f003e1a9c80f815700ca1ec411b883080db1eac1198818804b007400b800f00d60ca41ed8029061e0a84155904903961eac1e5833700c6362a00ec02500da00a41508029003a09143d8401d803e00740d9806502ce420a036c06d002e003c0358076805f103c0174077803a009428881f1016e0ff400f86090a92144403b8fc5182e3a4c2bc845a80ef007c2a481d500ca055c8108fc480db0074012851103e2005c007806b0a2a0084193850b065209a40e2806d016201dc04d87b70f5e077c04b80a305163ad41a98eb681470c9c1948ecf06a63b3204dc02500da02c403b801f002e142c0e280210a2a09a4007806b003a028c7b580630ffa024c04d40a3804a01b40588077002e142c0e280210a2a09a4007806b00c6007c355801d0a2207c404b8e93003a003c04981df1002026e0468d1d0516348204bcd570516354a03bc017003a14440f8800f00d621541e987b1106201dc3ff809303be023468f40778a220bdc0c4886721ee15e443181df0ae2358a036c2a1012e1ec2012c025054201b415580771035025e11c883080ef007c03b824d0f6101de2a4886280db01dc036801f06f2059c194832b029501b603b801f0bd61e541bc8025055601b43d58329065a11f404d801f04ae10fc0d980970f4d026e06c832d0656045421b817f05fe026c08086b90dba1b4c3a280a305ca2a543e040a3816e232445d83df0851026e010800f022e035c196832b022a0ad400f80b7065202ec45880cd066e3944727860708a9020e00f8257087e06cc1bc815f003a14440f682c905de08c43fe4077803e0ca4196847d004a0aac195811500ee0e940418257087e06cc413882520a2208c1fa806307be3632041c077004a0a84041823904a9025e177809681070cb41958115002e003c1948239108620f41ef806b00c60cdc6c64077804a0aac041801f003a0ca4195837904ae057c0b3843f013601dc1e2409b847220e204bc01f04ae0de40af801d0a2207b41644083803e0f6c04b406d804a0aac150801f00da0f6c041809910b2025e41081b304ae10fa041c083004a0a843d84083804a0a84155806d003e095c21f81b30f5501b60368083012a007c00e851106520cac04b809910720de412b80a28107020c00f809b0a92206204dc09507de007c04d85491041020e0368095003e0074288832906561ebc1bc82570106028e0af83c50cf641da041c09b0476229203bc67b15ca0b42036c831012e1ec2032c5eb0535009605882e904de007e1fb806d00ee20540328025003e) (q (ReplayFast.packedGroup 6 0x127c005865b022e1c0c0208cb3083a09ec6054041822e1c0c02091211815010608b87031586104a005c1170e06005c26984d90aee002c4b98ce08017005c2ba81170c9e19f40b28407080601040058019027e09f405f82cd03de3f8c64a8c2d03f63182020c407080605ec0158193031e02a40208c0518060e9c5ff418f880e100c00b8577022e193c0158193093e19d4269815d02ca135464a8bf9063232bc13a8a25079a293a0bdc017022e193c563838f070e318464a82011795045e33a867d093e005c08b8654802f00ac00b818f148d005e26984d5002e05ec25084a714ad05ee26a84d3002e294c2568a4c822f00ac26984d502f6045c0cb81930332066c00b84af0aee2db20cdc4d309aa0f1c52641998942129c2548a570aee29520c9c1930952134c26a84d9146a12bc59c419782f6045c26984d509b2065c25484af07922ce20cbc17b022e00ac1e4819389a6135426c8a37094228d208bc19319c2261c673841f022d064e2028ce682f700ac24f867d0cea134c26a818f148e19642bb817b1486091c17a845e82f700ac0c78a470aee15bc26a8197094a05ec0c98b530d36135426b8b4b03321db43ac833308a627ba0ccc4d509b22c942be869b0b39065e015818f148e19f433a849f0cb2134c2bb8b5909a60bd41238b0a831f00ac26984d5031e1b1c520418f89a6135425884ab16a104fe2018fe317f100ae0c7802b0e062b0c09f841318220fec605413f827e0bcc17c84d309aa06640cb8b51161209140ca4199827e0bcc17c819b1301065e09f82f309a6128c4bd8245161500ae561802a822f3074202841b18160f845fc402b827e0bbc179849f02ca05740c7813d0122045c0b7816b0cea134c26b86830c16112c6848c891822107c015826b053223bc0b781a103aa39fc1228233153100ae6848c11083e135c26a8285187e0fe4292802b19da2a0c80185a70c621b0c3628d030e661c741c7839507d20cc4656418f827e19d426984d70d0604cc13b827b1586182c2258bdb041230fa09fc18f027e19d426a8197095a12840ca9057048a2c620cbc18f032e04fc64c81990946260433a90570337091458741998cea13545ab82e31d262c2209fc1971932063c09f81990cfa134c17182dd033611fc25381a515e62b1c5a3419b8cea134c26a81b0827f065c24f815d02ca04fc4c38ce0832f063c24f815d02ca04fc4c3867509a6065c0cd8c9f038206ac0ce8b5c838319d426984d516e20b8c0d8ce93162906ae26984d9094e069e5a283cb1325066e0c7819709a6135c26a84d903362ce45cf8b308337063c0cb84d303360f2c4bd41a589a619d464b819d85ba0b8c5798fd91615066e0cb819909a6135426c84a71849066626984d709aa2dac5b883df16b9065e26c81970942128c59683cf1301065e26a84d9032a0f3c5db419592f212b44c6418f893e05740b2813f0cfa19d426984d90cb619642bb827d12e6063a0c9c4d509b22b24592418f9932081c61a417f82fe29fa0c3c6810ce6164c2c781810c1506162b980d0830700c481f41818baa03420bbc3070d5e16da0bac13100e5016602c8c1882a312ac6cd414f811215ac0f6414b878215020a4cd9d1efa0d747d9414786c60d120a2c537032e180c2ff8f9b028315a4068400380060c7a09ac00304a104be00190d2824f000c15841218006069a08fc003071904760018730822b000c71d410b800634fa082c0030bcd035600180d48203000c84040fb8006418207cc003144103de0018aa881cf000c81e40e3800643b2070c0030f15037e001875a81bb000c81240d98006185a06bc0031fb9008e001802281a3000c28d40cda23a2af2065c0cb03e64232065ce7903ee36da05ec0bd1d5d0306104820b1be902f6104820b1c1d02c60bd80b0817705ec20840a38a2e028a030c51700c102e60718146816f01f482c40b58006086c00d905281631a444cc40a38bde039a04cc69106cd01de234876880c317bc13340158542363a006c19500c200540cb800d0dd501863d4801b80c2028c00d80b701620f3c05d87ca8037018400d81970332446c3cd82250ce61f2c0ac901f048e1ee200dc099017201840cb819922361e6c112867302b201dc40e8319032a006c2898199001a3a4c17a809306e501de0cb819500ee076a04cc0a300c202f412682b5061e02c405d80b5013206140cb819922360894340857b0cf605840b390e110c2030415087f281831a7417f871920c633bc38a849f088a1cbc1d983b1066a0da4220849b1186233c2f180e1090102f6030824d0336065c0cc911b0f36089433d853f10ed02c6058819703321e6c45140a38146018405d88d9032e066488d82250f8e19cc0ac824d203e222205dc19703321e6a05cc061032e06643cd850d038e153a05bc0a300c202c405c80b70f8d02e6051806101620f641e8889e816f0f343de40b5911a0b5443b40b1814a165c0a840a380c2065c0cc911b044a028c2608159073d028e030819703321e6c11281590036003483a8093032a06646de85130af1026e0668c00812f3f4474640839b6207dc739406983e608246e3406180c220d412287ac80c31f5c030884d00d20bd417988510ff605d404187530f3e0c6c422408380c2213403482f510a21a3404188330c260bcc3fd809b012e1c1c3b8909303f218ea034c0a3105e) (ReplayFast.packedGroup 6 0x80a017c20b040e00bc1048ded0052013402590cf019e35ec1ae8f4c819f32947a3834f1e990136034804d1af501a601880ce80bb0e240a54015802a252a017c20700520c3400680690ac200bc2c6805d02d2168409f8ff5219e0e540b0815902ca040c06881830a6a0e5c279800f0392070410a413f8b4201f40b4858d0ac20c34006821f0a6e03440c9816b02ca057c09f828680bb00a4017858d00d215841048207001a08dc7eb8ff5219e37040f1816102b2072485085a10206059406885330a6a406474d805d124209145344237805200bc0348207041237a42c6830d001a01b4692835d06ae378c6f28387029501b62b081d700da43e40f74203824a15e20c7c00d0405049618682210a6e063a017c0690ac200a40178125040a08a62bc81db0269085e4b982159e8635dc1a98f3a840b00340f38203840608ac07e80e70ba646b20f3c0a11299063e2a5810501b900be03485610412081c01481250af204d40178de3006e076a017c207041237040e48029219e086c0ed8ca51bca00bc281413594561dfc35281a8824b01a42b08029061a003411080df0a6e15e42a5819d020a051434f860a81070c5484e8159040501661c7805880d3081c0f98069072a3b84014902b0c860d741a78d5b194a3b8a02dd18d0a7604d48d6405783ea083c73e4051810607d41068dac809b3d341ae804b9d4e3cfa01cc59f21ce15840b68085020500a60288039005208540ed8057009631f46a28e8b06ba0d5c743804d1d11015e025820b041237b46bd804b1e9a0d741ab8f3f1e8e013601e805b00ad012e29b800d21ce1584008808503d603441328621059900a6028812500fa438c018818f037e422c10a81e721d21524014814f00720814745804d057a04444a688ef0552012c1ea8ad6824b00a4028812518f9063e01480512082402487390e318f900a60288039031e43a403e81e921c60424014820b1e9a085c7a38037069e3cfa10bc25d042d079e018804f00ad063e01c8051041608246f68125a012439a02ecde71bca0e9c6f44057977a01f4283805703d1014602e80391ce607dc6d881f91d1a0e547438051024a3512028c05d007239cc0fb8db103f20144746413ba012438a028c3951d0e3a2c028834f1d11017601c81f300d2082c77383951dc201740928d5a82571aac2a5412586ba190a02ec20b007207cc7738069072a3b843218051069e3b8a01cc20d03ea081c01c8dad041e39f473c83951cea0d3c73b805106ba3502028c051129900e610a805d0a92085402e80390ac207ac873808501fa040e00685450b420594068405d807215840df909d0af100e601c821480af003401181c5021a098c0144039820601f40f48229041e081c62282050622003411b81bf007201748718031021200a4845916f024a04ac0888e1d01e23aa402b804f08f2143c477823307aa2a8409d8a80824b07a4084800d02ba015e12e8022807308dc081807d03d22ef4283820f040e3114102800d03b6354411c811101da387485f8039024a00a402b81e7031d08e6081807d041e081c622815702b204fc70e80ed022108de081807d03d22ef42839041062a01cc8718155000e076c0148257038908a62a4826f037d085652d825312510816102820703ea083c1068e711d0a43a46d742059d0207cc10582091daa3c248748dd88097012c89241d191de0f540e842019f66082c75041e784c6079c01141ff9d5a36ea0fdc64702e107c62a2818481af047c24a404d801a035c14d804d0ce21a042d140c7818e0a12026c065009a01aa0f6c949129e0afa032c065053614cc2a541e1985e439c6e241df9e5e082c74141d99b5638741088da083a3285c5e88ad711dd03ae0f6900121ce07b42b2850701d6153a0d3c1a7039f0f544bb41cd823e126a010c309004203920e5c58b234d070647883cb07aa29d208ec11d1229015e02b8053015106c60d881c11cc6106c72241c18806101472641b1954a39aa071d00b225101b629b806d0b42038c06885ef01c9037e06f8d9882830c1c1be817b02d605020bbc177036203cc0778e128363350c0788d3282ef2b046a6400b801605da0c1c00b0305051600581448357002c19f41a580160dda0cec00b1fd5010e00580428337002c7f3419980163a420cbc00b0b6d064e0058f9a831f002c7e1417b801641fa0b8c00b186d05be00584fe82d7002c85241658016429a0aec00b1cbd04fe005879681bb002c06e41178016406a072c00b0d1102a6005817080b30f04857402b801601641a440178c9a176a005c02b0016005c26984d709b232941a7835b08e63342015cac319c6002c1a880e48017002c01b80168017002c5e58017185e0824616400b8016005c6608c2f041630b200bc02b088a134c26b8473002d00ae01580178152005a015c117015200ac5ce411786b20d84072c0a91991030e11680d0817f23f447c84511201002e00583970185005e00b8cd080570d640154041848208bc4a04017802e2ea4015c3551741005e1ac835719c5002e08b800b002e134c26b85d908e1002e26a84d3001600ac33a815d203e117c05f816f02d6134c26b815d02ca0394020844b055e3222072c00b0056134c26a8482817f045c2ec80168083002c01589ca8017045c26984d70016101c1fd804101ca448460840419726002e33e80170cea)))) (q (q (ReplayFast.packedGroup 6 0x3d22036c5070a62151c0c7806880c3000c007801700960c440ea80d3033e003404f802f00da0314073825f03d900be00680d9005d005e0078003185e005c03d81be802f003c00181d5033e003468a815f002e152c030808f0b22039c0618181044a02d406a82610505023e0af90cf185e0034115812f02b2015408383930982085a00bc00d0a0e1424298854701c208ac09781ef02c2035412e801705050186107800302be3454867800d011e030c112805500c1023e0af8c2f011d030e2c880e704be07ba047d0cf001a08ac097815900aa041c1c984c11f2101860018c2f03ea083c7778d6306ae31e2028cf470422379201ccf3f0422378a007c00303aa30bc00780510b3e15140308039011e44ac051c10d02262a6c1ae81f71bd1023e001805104a607542cf854500c200341104061833e00343cd8ff5025e0204061405180a206fc60b83171c2204aa028c00f00060754617819f001a433c06981150d0219cc07e85950b2246341dd818100a20e4425f897d12e6018410a8f4f1e760d14204842f1e9501860fa820d1bde37347038d2b06a6088c2048df91c0210bc72d405d9a46376c1a98ddc801f000c61783950452072412981d50b3e1514103823721d22a6c2a482bd0b42067c00681f1072e15dc00780110126028c84588ef036e26dc088823302362a02007c003185e08dc15e81d5033e003c047806100b9003e11b809300f20d240078215043a0af411c815709e6044415787988473304c477915107962a5a11bcf051aca0d7478142319e0a35941b08f068453000c0ea800d0392167c1298545040e08860f88577019e097c0a84207833e003468a879b018604ba0e4c00303aa067c10381c9037d081e006811502be1a0433980fd231a131402883ba83fb356476c835d1dad06de118915115120a844e041139bc607dc77040f980fa07f203dc003033e409c0db8c17062e0c541298073012601ec34586710cde19cc355817302ae01fc2b680cd01f2044a0e4d0e90006067c81381b7182e0c5c18a8253012601ec6cc868b02e60b3c002415182a2072411882d5126101360db8c1704a60132102d12b1be9034e18a831702b2427a062c00d018a034c09742039c7235bc0778f2e83fb2ef42b481fc83db07241248b2105ba2baa0e4c95105ba25a20a8c24504662a3416e8aa2818b0034115812f02b20312089c04d0116024c03982cf000a440c0e48203015e08cc1248abf143a2a4c55b89bf01fe12c42358ae8800b022c026856f072e044c0f6800502a1080e0f3823511da0aa449741fd81ee44240f441ed809a079c11a80050ae225020f3c91312ae263c4cb8099127905461198abf143a054455a404d809a079c1198abf05ce28720f3c91305ce265a04fc0fd045602841138081000603dc04f80b900d2012a0e4cd7b03f2356a0d4cd531d6203b470f418f845604bc0b3808120f207ba0b2cd7b042234920afc03b0f39052e4a582a112c901b6188806d049228bc17382db16422bac30e802e827f37041088ec280f701ec0494115845604bc0b08227171e05b412e864c821b356c0fb8d24820709bc1298a30814f08440538d7a819f01b4122823315460b9c50a409f818603da036c09f00d9012e025820f041a3782061ca450047043401140918122091c883409781e603b4732409191e609244ee406983da0924477405d8222016e47782af00af0aa41198a8080a7068c013816b052606ac0684005849208d44838941000a24e2026c249046a241c1738940809737641088f08805f176434f865680530aa44ce82db1385008e0f2800d0185000e025800300ae01f4014802f0046013486790e300a625cc0f38ff480a700c47fb8673129a004e0098114809b012c0348023805e008c0268029219e25cc81381db0efd00be001802f1d16083c751404d8006012c017802900a6083c6a28e8b06ba0d5c743804d1d11014e6a88ea306ba0d5c74c8e9f009b0e240264023800600a4025802f0046083c6a28e8b06ba0d5c743805d1d11008e6a88ea306ba3a9c74c4003809600a400182050052000c867804b072a00bc011858d0b421e6c7fa8fd5035215840b4816102b2040c6c1839709e6013e0e0823f0482285c1e3895a8047000c0258395005e00a46a38023044e463462691ac8047433c1ca8b8f031e05640509075208a25cc6c140038006013c4a6804a8007016c2d080290b1a0c3429b800d030a064c0b5804b072e30c404b80030122056402981070045025e02580290b1a30c485f828680b714dc0258395005e00a4186805b01be152c0ce8d4680df01bc122824114de29cc2288a6a80df0bf4037823f03f9015e0178057012d000e2c6800d205a000c0b4810902c9027e171832e80db242c173896880b7003407e855b00b5014633d8c4d0cb1012e04f820d005e31f40148db700da36cc01b8d1b00960d5c0678db4809700bc04f820d005201b46d9803718fa01442b0800d009608a2036c02f013e08346db806d06ba346a036c02f013e08346db8c7d00a200a4186800d02961634036813e82970034025813fa19e32941a78db4813f00bc014813f219e3a2c0a58d4506ba0d5c743809f1d11052e65280371d120d3c743413f805e014463e8029061a0034110804b00da35140178c7d00523a2c1ae83571d0e3a24067c387009b0f047ea404b8ac2) (q (ReplayFast.packedGroup 6 0x7e40238d6e81d70c24072811701d503be07783628293351c10581490362361c1ad8d9483630d7c1b08f6e835b152423d411b80c20d4c08d806106a62ae41058dfc824709dc06481230422399202ec05d04223c546b783531e3d04a607c8101069e032a022c08b201201d42aa804480eb00c4094900900e9069e15e846702b906968828ea082331bdc08c419583fe082c1048e0c83231ab423d4119832207cc0fb8118832330841048bba831f0ba40f44183863611ea0b4c56902d1060623d860e827706fc179813a81f303e40f982091b9505ee0bd8edd03e63a120bdc20b209901ce039807d05d607a20b7c0310252060a02dc11100b60af20b6c07300fa0bbc0f44101820207cc1048dc882d30b1c0f54165839e0f5461283c7094612dc4ad416185a20bea01cc2af00060b4c122803882bb45bc122915882a7054c4ab82331525054e1248235126104d6888813482a340cc1248235128104fe7e78249046a23b209ac94b04662a1a097c00305a604bc0f38233156e2afc50e80b1152504be00182d3049208d44838941126202c449d412b83ee34d2093caad14322abc5e18aaa8247032407682111b39046e1048a70822b40dc0fc820282271ecc105900c821b377c1088f2e8207040c121913c820f041c120824311fd004e008801282130d2c32f410791d609244d7401b8b1a086c00d830d0d4e04140724103924e092453e4101a25a39d207ccdb503ee39da055c0ab015e346c0f98d1e81df1574075c62101a1004e003801281b711ec3738e0a81b313ec0d2801e81ab05a41778072807333cc0ca84a109462602017c4e50362082401c802f1bed034e76f81f91e6d033e6ff8df706a634c204bc0971a7a03c46ce40c98d6234640788d2c80d706c458180ed035900e620584211c110056048821900d200540358038818f03141088202818b1ac469140c1819203da05fc271073901b60368245048e265a05acda9042239a2035c03508d601aa059c0b3016a107420f8f16816b3c4c2108f34816738b4717841b1c6d028e05180a7206e03bc0fb8d22815b389c0fb8da6814f3b6c0fb8dde8147368c0fb8e24813f394c72483531a75026e22782490c6e02fa04ac9731575023e6a781f31ac1020e71485868103029410f807b92e63bc203ac37502ba2532036c96904922c82035c2910df61de44ac8cb680af06cc0d18056806b46ec123803480c303045d94033a01201ac52280331fe5015e10c809100d211b400a80390f0a0a4406d89650dfe1b44790405182da089a026d02b009725cc0654049809236e40fb8e7a807f049c0634039928a092456840358492258a017c41f1be5005600182d3048a091c00a40299216258404d895e80470b140428a44801f2e3c1cd82f113a1000e001800f004600a40d09023001203ac6e840298046000c0079031061a30bc0d09023000e3744014858d005e433c8228035007201d40b240358006003c8118023061a3744014858d005e068400390cf208a30bc818820f041a37d484b8d2e805f068401f800d1e823d4429b81450d4e17ac0bd802f050600842b4811f0b7a18a2014c00f0a9e14dc069877e8047000c00790312046068401a80090046439c051800f00060684011800921ce00d4811903103ea083468f8dc906ba3732011c003001e0684003803520620c34011804d009600a48679045042a01446ba834f1ae501461ab835d1e710136081808280970834007800300460c3451581a1000e00d48119031001a00a486782271fea05b4822856102c20964116805d01f60a7a014c5a11456068401f800d1e823d4429b85eb00a605ec06e81ab00420a0c08f85b10c51008e007854f0a6e04d47084017a01611e2007c003185e075400780170a92094c2a280fd009a008c15e802902ca04446e8814f00960abc1548063128a143c12c895f03d20044040834b078a014419b895a8053003c001804d185e08341078d2f041a083c0018e0506ba0812011c00f009a37440ee80030096005c2a480fd0a8a094c0ea8c2f033e00347fa812f018a025405c802311de09140148165027e029c03180ad178a2f041a689c7133a270c145828d01fe054a014c245041e083451380291a5e018c4e3404d8006067c007801703aa152402b80610099017e54082331289013612980fd000630bc2d1805f0d5a07e4026912b15350136338800d00fa040415e8003185e044402d804c80c3005c2a480fd0006003c0ea819f00c1015e001819f03aa003c00b854901fa01841298c2f1b26168c35686a102a2033c5a382591f92042413980f9057a083c088846d00da23bc188805680db3c9c6b78f371e5e0d5c02384791e3e0e4c1a18f330c6a069a030cc2f001a0c348678ff51faa057c09781592116041c1c98d9302de007202fcc2f225635ec8668f4c809b11ec11840479e2a0d747934017801e005c6e88047037e053c8138317062a013433986ab02b2152c29a83c512e631ea023c003001e005c0258dd103aa30bc0cf800d219e034c036809f00c2059402386810ce6164411181810c16017c63d407586a6014202fc97306ae11bc72d8050808f003c00181d5002e00340cf8c2f1ba2012c069806d00c204fc0c88165008e027c867830d0436071c115812f01020154059802300a227440f7809106420d64297856900be06740918deb00ea) (ReplayFast.packedGroup 6 0x3a9c0018017061a01d40a44081802e00ac0018015061a01d40ed8047012202040e4806d010502060018017061a01d401580da80db155409986ba805700ac036831b010244ac00a801703aa40840ac8225190a0054303801703aa003481081590456039c33d8681044a3dac00182c305da170405f83a28103003400b801503aa01b481081590456039c34090cf0d5630bc30585b322562a9c00e406d801a005c00a800303aa00ac023809100fe015c073867b0c02181c8678277185e09ac2e0912b012e11bc499805d0136011c00a897d0006005c02b90cf08de24cc2c886071a1601b404084b520f5020604080b9019a02d2040c0cf010208447364097a256005c0ea809701370e7404e80890449025e00b81d5219e0054023800d0006024403f805701ce44ac2b1847280af0c341158227033a027482c402b802e000c0ea8a61219e005413b8c2f0a8e0c34023800d05a6345413c815f01360be40988139012201b4015805700d2030c4be912b0166025c05c809f019b106c3188e4a817303b4210841f1b09025e0408e2b03f239b2040c0ed1b3e10746c44069861a06dc113405789e225cc01a84691269005600a831b00ae02046de80fd002e011c001910100d206cc0ed822b2012059c0bc85010529020600b80fd03aa08ac05090cf208a059c00a831b185e015c023806500d244ac02e407f800630bc13b809680af005418d80470006005c186807501fa01fc02b81da80ff0754066815e802b005c023807f002a02e403f80471a21005600a80fd002e011c001808103ae00c411381792025020603f81db0006005417480fd002e011c0bc808117ce3fa205cc1d701a5005605c804700fe005c00a80d3a19e0252066c22705de05e45f340b980fe005c18680470006005403a81da802b068c0d9801480ff000c00b81d500fe03f4115809d044e011c174817903dd026e179815e80ff30bc0018277002e011c048807f08f6025a03fc0350432000c07e81d50456024405082d302be03dc17c80b900da01a48ae897c802f011c0df831b008e06fc1838003002e30bc03f90210d5640240ac80751b7a02540b4814f0aca0f141a380e480ff005c0eb8c2f008e01fc88080cd037e000c09f82a9026a143c179809b00a901fe02380170276000a00bc047037e005c7b5813f00fe034c7f7910101e60152069c07f008e06fc00b813f1ed6000c13b80970177111402a407f808e06fc00b813f1ed6151c001807f03b602bc0d88123010502be2aa826d00220df40e2407f837e1aac006800304f214a48d7805500fe111430583e30d0215b40824017802e011c0df8003027e02bc7f7910101e601ca057c047027e005c0df800304ee025c222807385e601560df800305d20bd4097821102a206fc00182d305e60ba409781530ae2079c11980bb01fe287200bc047019a0154001813f00e60754057817b01060aa41368017026902be0df800305d2449a039c055088a011c0df800303b609e401d82f304d60ba417a8073025e021c0a881f90ae204d434681e7055232dc119817d01a635643c08ab70c6202bc84c4055808e04fc001805503aa036e0d8855500fa044c0bd80f30c1d015602381bf0006076c02a803b00e5015602381bf0006076c13b826b022a021c1548134808f011c071804700aa30bc2a480db00060c3403a4055808e0154071c6ad2029015602390f500a9031e6a1820b1add024e07e8c31012501562a4847b018e011c2a4854501c6382c0ea8ff5219e0154895814281c7000c071809704ee04347f740e3869a119c4ed824511f9031e0638549008e076c0d9847b01fa30c40068149007a0e242d183c10ce23f5454781df03a20802049c093007a0522063c0030a9203f40238c3103aa14a43cd82ef13a244ac07e8c310006407429440478a9203f402380c7185e36f408d83bf01c5046e0019009031d038e02380c7185e36f48808549034e382c804805b08f245240f440c7818e152407e83be818f05b402380c71b7a000c0b4854901fa11e40718111060e1abc07285f305d2448c0ed40e3808e031c2a4816d08f23fbc001910103b603b40ec912104da038c08d416d808e031c7f7854901fa382c1df818102da119c480823313810606236806308d22642086c0f32201031e2a480fd0e9e043204bc097018d05b647e82331379050e0e78211028504362a480470219017e0888549057a075400182d302ba11e48d58cf70a1e017a086c2bd022211b408680fd0322168a086c111021a000a023c003008e011661780370089011e2a480fd0e9e011a085c5450cf2042c07582fa808f152415e80fd0b461ab40ae8467008e0604001807d224e0bbc049803d08f60522023c54901fa168c338800303aa00ec135816d052e016c02341b98372192c3bf830703f606e2101d06f1de107fe3238a2b01c907ee0fd854c83fb150c01080dd05f507d68119175010507b60b5828481772adc55f80bb1439025e0648211012d063600f818c83d7046c7f741dd9b0607cc6ae41cf9a5a11746fd41998a96384432586470331048e1538122839302dc03e8ae50339071e186902b0b2e06de05b819c81ef075468a80f6836305dc10580970405048e05b906f03390436091810c8107044c0bd80ed010504866a4820b1b21045e300854701ba067417d86210c4a0482023d12b03fa))) (q (ReplayFast.packedGroup 6 0x18047ea81c903fa0774848804e802f000c0038015002e15142cf8c310aaa0c342d0800d030a00960b58024804f00340f840158006001c0008027008a0c1c0188003000e0004013804520460e3c1cb876b21d2167c0068395008e14d400a8020808f001c2cf81dd077a0704120822f0f4a24ea010c3070b3e16842a880e90c0206740d580dd0042047c0f68628808b0e5c3b581ac804f001c1ca8a5b0002000c1cb85a1008a011c0ad8027021e13cc0d181db14b61524185805b00be01661ae8b90808f296c00380010006011c52d85490002001c2d08003072e43a402c84f308f205742cf8045072a1514222856f001a01741c78577030a0ef40b2811f06c5017652d805f03b901662a2859f0b4200340aa8131021615dc0c282fb02d60b42023c549072e168402384f308f5011e2a2859f0b4200340ac813102160e3c0c28739028d00e605b879a806300c44d48046805b240c120822f126d00060168007072a00041c7859f00e2007429a9029204200340ab81590e720d140c2800b042500b60018007071e0e54022806d005a0f0401c40578ae6001a016c003000e167c0008045072a15142a48307072e42dc04585a1001a0b4c80f914302aa05641c78185039a1ce40058193031a007c3738127126a08cc612897b12fe2f0c487400180060004003859f14b630c41868047072a00747ea80a500b240aa000c003000e00040228395005a40ac01ccfd5003900b600180070b3e000400b8c310aaa0c342a285a1001a158452280d1058600960c98284802f075401d80d50f35000600180070b3e01141ca8111003a000400ac555002201e482240018a92001c1cb90b7034e24d42a48007072e42dc0d3800102ba0af41ca85450b3e168400683d5071e15dc0c28193032e007c06b803912b9001e03080070006005400b802d00ba009402b8107220201c47f780ed03b21aac80f81891b7a0c348d3819d0d764162030c02d00ba005402b831b0206000c00b8025000e041c2348e0a804b1aac0d0901f05d2009400481591ea2420a02ec0150aa6015e00b90f5005900f60f78fd70a6e070a016c017061a001c00a800d00061dfc01e858d005a150c03880571b7a3fbc02e8e0b033a440482c856901da070c07d81d904b605348908a9f03d5017600a806700c6118c4914057805a005c00a877f0b1a00f418680070006068403f826b0012015c0ce8f5120b205340b3902c805b001c0168015007a01c47f7910101da076489080170efe163414f81bb000607ac29a8e1b069500b6001801504d630bc818877f002e001c2a88f410a6614d4037829f00b9005e003801500060b4c4948a5b0d5e00ac0308071002e36f4749807f06360ba417a844500f609041178041120e24c449d80b101fe1a442588211005901ee00182d314c601ec1198a5f14222964258808d07aa271203dc919120a247404c8926802f005452d8307000605a400b8fef00ce01ec705819d0636072c0e08aba80f7005403384631205018600a802b14b6001c0308dbd030601fa030c01514b6000c8009084805701ec120822f11d9005e0d082e9035d001e00b830d00560054811800300c21aac80f8007020e01f42aa80470102020c30080b7234e039203ec015000600ac00b80610d56407c003810702b20c34008807d1a2a07d40de826d06f9020600a80030056005c03086ab203e001c083830d2046155402381b0800f0564355800d0a8616348168ff5028205d40038fd280c3005c186802b002a408c001877f007a16340388c310aaa06c40db8082802f0054015892900e2296c18385430d5e408c045800d00060b4c18d901f03123fe400b86010246044c0bd81d3038201ec101806301da03744938905121224b200bc01500e2408c00b906f0406044c1b0860e8057000c07e808118621554015801500e2408c0308fe90106056487b810680c300540158081000643d40c580608103005407e89290e9e00aa03dc9a7046623aa037c29d1fe900ae0018015005601c481180fd14b630c42aa803d01061dfc222900117ce0b0c037900b077e11e2037c015007a000c169829f018e018c03382fd123e05fc48d406185d22f9a023c37502dd00f601e8245048226aa01ec8f3047e23aa015c0fd002e0054811855300e200ac357901f0312024a015c0151e82005403890010aa603f400b8c31204600340018ff5219e1e6c7eb81671faa0b0c0908295007a0e4c14f811d216e01bc0ef4017802a24a43a78a5a802b00542a38017061a011c0068003005601ec6de80810c0e1804304806106363dac04a8597033a037416390590ad2047c314816b0d760a12030c081005601ec88080150a8e011c0488085012a11bc1a2806103ae3fbc0f580ed22420762030c047002a020403d802b010a02544be846f0c0e02f43008dbd002e003400181db00ae00dc804867b01ce088c03090830842106c16181d9032a170425a86f0810b005404086090c02181c015807b1b7a151c00b830d001a000c0528597033a045c06e82c720b215a408f862913a202140b5865f050a2a7c09680a8810300ac03d8dbd002a151c00b830d008e020418d90210d5602540ac8597219e06d40a2860b0bca17a45338108810301ec0158e0b008e0244231897c80f700ac00a8017061a011c001807503b6020418d80970392071c03d40978056) (q (ReplayFast.packedGroup 6 0xfc017400f80060014003800120122e3c1788a448013001400081bf06360c1c0018007001230bc00786ab204201d40ac801705ea46342bc8d9901ca157c1a383c4801f00040df830700060664003400b861a0662004c00b171d001600080070006003c0088307033240840ac80051fd20bd48c640058002001c002801100060c1c0cc81db204205648bf8547001e005400b80090002001c006800300260bd413681870af20df42af91290789005e000804a802b00040038003060e06640578013001311140044013800204fc0bb81f3206e002407880f31a6900460018001000e06fc18681990a8e003c8158091000a076c85c80df0a82004430486070c0206740d5918d0ca6005402680f91b7e11bc4be8013224204041a9841b011d004e00182f91b8a001c329800100262d3c1c385bf01ea032c055814b048e00a200ac007000600040df830d033200140ed80df001e02448158541002206748c686530c1218040d586070a8e0e540ee89731fee25f400986bb0aa9004e5a785bf00d50046003801101f201241aa80ca80230e5400e400f800a0004003800d000615845c7800b024a076a005d08f05da06fa004c00100e6000a002c009000e000c0ea8001001a00141868227044a03840cc86810af619cc8c681590c9e407c3058091088a003c83a800a801f0be40af40058012001c00181d5000204fc0df8307063606642a390211ed605cc0aa815700ca04d400280bb000600040df831b04ee00e405181f703520a2c135805501e2388a002c001037e000c003830703321aac18d8277001a0e5c13c8529072a0e3c17482f500aa00640e6918d1b32054400280e50d1e17a406c84468013000c003800900022e3c329912b001d002e00081d5037e433c00380030ade00d44b98077001609140318d2b011a0be4517400b800206fc00182d312ca33bc603814a801300ec06a4001802601c40038013185e0024183859f0b42152418d800108f2009c0b5800b032617b45ad90d9050900060048013063615240008011185e1b9c02440138026004400385a10012407c0ac902d03120c6c00a8445000e15bc00182d305d20bd403d8241045e010449d8907016224c200ac0130022001c2d08009203e0564816802b0002000c00a82770092118c01640158026004400385a10012407c0ac902d005600040518015007203c4079812a80271524004831b08f6004400385a10012407c0ac80010b3e004c0ea80cb00920d6c1aa810101f20e1c39c85408027001c2d08009203e055c00681db0026021c14d85b903e1004e004831b0a921b9c00385a10012167c006854500ae0344005800304ee00442a48001014e273c0cf8fe3060e064c00f818d128e0aa44bf40118012004487b8003001a001c0ac8ff50a6e055c2b080d1002615842cf85a10036154482c81410385004e7fa853700120c6c1838001000e167c2d0800d0a920c8c0ea8031033611e422581a513a608246fd83571a590046003800300120ba48474009800e000c0108277002200042d08013001240ac81680cb1faa056402788e9025100262b0801b0c8e4164163800901120bec09b8e608027000c0108277002200042a480130f36032c0eb81b30079004e003859f002200840098003001a15142b080d1061a009400b9121006243ac2d08197004600040d6909102161264562839a8027004c86c4025801a001c00885450ac20344018802122420072010c011000e167c2d0800d000600cc0088021006e00042a480250f3607540d980cb007b371405588ee804b00340038011004244ac2a2856101a21684186859f004900e606480c480430044003859f0b4200340018021006700cc816879b02ce028429b8f411fa6014c0a64033861a167c2d0856100364164163800900a200f40d085371e820514029828480370c342d0801b02e21542010c01100020084019902b1faa04a2019c5450a92004418680070b3e168400680030ac203440188033002e11ec23b84f302ae066a019c00d000e00442a2856101a200c42d0830d0b3e064c0108003003a004c0194031861a167c2d08fd5014a0dfc0778e5a80431514008830d000e167c2d0800d000607540288a611fea1e6c0f281e30586059c05080d1032e0302008ca5b0a920af40008007001a000c088846d0022008413b9121023200c401c85450b3e16842bb818502d606b4279909102aa042c0b04039829e0e6a018c01703e1008652d85490002001c001803900420c2c0b1815b0612016c0218391027a00c2021c10f00b2320a01cca5b0222152415e846d0022000400381d72012078402d850f08ed00c62bb82fa8043296c0888549057a11b400880070b3e168400680030042005c23d8477212200c200bc5490b3e16840d684c10216005a018c10b06c5008652d8027000d005e1b184768023151400080070b3e16840068003002a09dc024856121ce423c0688011201203ac2f7918e802b00040038015009202b461780a3019203b40fb8d5e802b167c2b090e722d2053c004801120121ce48228fe300390006003859f0b4200340018001002a30c42aa8031002e01148118020806314cc29b8038802f000c00a830d002e00c400b8015000e168400180470aa23d0429980398072010a023c0172046001c2cf8015072a0c340008003072e168400681c700d2) (ReplayFast.packedGroup 2 0x480050002000c00381b90efe24a4355901f02b228ac7f44009800a0004001800703721dfc3558929061a00342b08b8f020a07fa002c003000e00040028009001600dc18681d7185e00348048075001e42e41138225009a4634050917f0c9e194c4be90d905e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25063 : (runProg 6 (evenMask 217) (s25063,get4 s25063 0) p25063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h86 h88 h90 h92 h100 h102 h104 h106 h114 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1084 22),(R Z5047 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨(R u116 Z3105 116),(R Z7016 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4528 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5432,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2303,(R Z6459 u92 92),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R Z7227 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4749 u72 72) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5727,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6683,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3581,Z7629,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4888 u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,Z5931,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6842,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3863,Z7764,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z5115,Z1168,Z1168⟩,⟨Z2156,Z6174,Z2156,Z2156⟩,⟨(R u127 Z3163 127),Z7063,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4636,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,Z5462,Z1400,Z1400⟩,⟨Z2349,Z6514,Z2349,Z2349⟩,⟨(R u127 Z3292 127),(R Z7273 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z696,(R Z4776 u72 72),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6718,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,(R Z7659 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4913 u76 76),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u102 Z1975 102),(R Z6004 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u116 Z2896 116),Z6884,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨(R Z3946 u106 106),Z7792,(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5174 u106 106),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨Z3202,Z7129,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z441 65),Z4680,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,Z5508,Z1471,Z1471⟩,⟨(R u102 Z2389 102),Z6564,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3395,Z7348,Z3395,Z3395⟩⟩,⟨⟨Z721,(R Z4812 u72 72),Z721,Z721⟩,⟨Z1808,Z5832,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6749,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3713,Z7696,Z3713,Z3713⟩⟩,⟨⟨Z966,(R Z4964 u76 76),Z966,Z966⟩,⟨(R Z2027 u104 104),Z6057,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z6921,Z2961,Z2961⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨Z158,Z4458,Z158,Z158⟩,⟨(R u90 Z1271 90),Z5219,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u36 Z2256 36),Z6312,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3232 63),Z7159,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4720,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1514 22),Z5643,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2477,(R Z6632 u104 104),Z2477,Z2477⟩,⟨Z3465,Z7434,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R Z4854 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1836 36),Z5854,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2733 113),Z6789,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3773,(R Z7741 u104 104),Z3773,Z3773⟩⟩,⟨⟨Z1037,(R (R Z5029 u76 76) u106 106),Z1037,Z1037⟩,⟨Z2096,Z6094,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6980 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5051 u76 76),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2144,Z6147,Z2144,Z2144⟩,⟨(R u116 Z3114 116),Z7026,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4538,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2318,(R Z6474 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3263 127),Z7239,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4755 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6688,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,(R Z7641 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z787 79),(R Z4894 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),Z5959,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),Z6847,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3873,Z7775,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),Z5140,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2211,Z6194,Z2211,Z2211⟩,⟨Z3175,Z7080,Z3175,Z3175⟩⟩,⟨⟨Z366,Z4644,Z366,Z366⟩,⟨Z1404,Z5487,Z1404,Z1404⟩,⟨Z2355,Z6535,Z2355,Z2355⟩,⟨(R u127 Z3296 127),Z7285,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,(R Z4781 u72 72),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5820 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6722,Z2594,Z2594⟩,⟨Z3665,(R Z7673 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z937,(R Z4924 u76 76),Z937,Z937⟩,⟨Z1980,Z6012,Z1980,Z1980⟩,⟨(R u49 Z2921 49),Z6897,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3982 u72 72),Z7804,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4358,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5178,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u36 Z2244 36),Z6231,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3215,Z7133,Z3215,Z3215⟩⟩,⟨⟨Z455,Z4692,Z455,Z455⟩,⟨Z1494,Z5597,Z1494,Z1494⟩,⟨Z2401,(R Z6576 u104 104),Z2401,Z2401⟩,⟨Z3420,Z7383,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R Z4834 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),Z5837,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2691 116),Z6755,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3733,Z7707,Z3733,Z3733⟩⟩,⟨⟨(R u24 Z971 24),(R Z4983 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z2036 36),Z6063,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2976,Z6936,Z2976,Z2976⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4472,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨(R u36 Z2260 36),Z6334,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3239 63),Z7168,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4733 u72 72) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1527 90),Z5659,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2493,Z6654,Z2493,Z2493⟩,⟨Z3493,(R Z7446 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R Z4858 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6820 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3829,(R Z7748 u104 104),Z3829,Z3829⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5033 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,Z6106,Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R Z6985 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4180,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5058,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2148,Z6152,Z2148,Z2148⟩,⟨(R u63 Z3127 63),Z7038,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4548,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1366,Z5450,Z1366,Z1366⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7250 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4764 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),Z5738,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2535 113),Z6698,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3615,(R Z7647 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4899 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1967 102),(R Z5982 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),Z6854,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3878,(R Z7780 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5146,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2218,Z6202,Z2218,Z2218⟩,⟨Z3194,(R (R Z7111 u92 92) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z375,(R Z4656 u106 106),Z375,Z375⟩,⟨Z1414,Z5494,Z1414,Z1414⟩,⟨Z2364,Z6547,Z2364,Z2364⟩,⟨(R u127 Z3300 127),(R Z7295 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,(R Z4801 u72 72),Z711,Z711⟩,⟨(R Z1737 u38 38),Z5824,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6730,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3690,(R Z7681 u92 92),Z3690,Z3690⟩⟩,⟨⟨Z941,(R Z4935 u76 76),Z941,Z941⟩,⟨Z2001,Z6027,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6906,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4000 u72 72),(R Z7822 u104 104),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4366,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1256 u26 26),Z5185,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,Z6250,Z2248,Z2248⟩,⟨Z3222,Z7140,Z3222,Z3222⟩⟩,⟨⟨(R Z484 u26 26),Z4700,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1499,Z5605,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6584,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,Z7417,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z737 15),(R Z4838 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1820 36),(R Z5843 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6762,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3758,Z7722,Z3758,Z3758⟩⟩,⟨⟨(R u24 Z981 24),(R Z4989 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2040,Z6070,Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z6944,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4496,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1322 90),Z5265,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6402 u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3249 127),(R Z7190 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,(R (R Z4739 u72 72) u76 76),Z581,Z581⟩,⟨(R u90 Z1533 90),(R Z5688 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2503,Z6659,Z2503,Z2503⟩,⟨Z3500,(R Z7472 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),(R Z4879 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z5865,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u22 Z2768 22),(R Z6828 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3847,(R Z7753 u104 104),Z3847,Z3847⟩⟩,⟨⟨Z1075,(R (R Z5038 u76 76) u106 106),Z1075,Z1075⟩,⟨(R Z2130 u106 106),Z6126,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6996,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1096 22),(R Z5095 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2152,Z6166,Z2152,Z2152⟩,⟨(R u127 Z3152 127),Z7048,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4626,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z5457 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,(R Z6508 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3271 63),Z7255,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R Z4769 u72 72),Z690,Z690⟩,⟨(R Z1656 u88 88),Z5746,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2539 113),Z6713,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3620,(R (R Z7653 u92 92) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5994,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2859,Z6873,Z2859,Z2859⟩,⟨Z3882,Z7786,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1190 24),Z5169,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2229,Z6211,Z2229,Z2229⟩,⟨Z3198,(R Z7116 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z424 1),(R Z4668 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1454,Z5504,Z1454,Z1454⟩,⟨Z2378,Z6555,Z2378,Z2378⟩,⟨Z3327,Z7302,Z3327,Z3327⟩⟩,⟨⟨Z717,(R Z4808 u72 72),Z717,Z717⟩,⟨(R u36 Z1771 36),Z5828,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),Z6742,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3703,Z7688,Z3703,Z3703⟩⟩,⟨⟨Z952,(R Z4958 u76 76),Z952,Z952⟩,⟨Z2019,Z6038,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6912,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4006 u72 72),Z7836,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4440,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1264 90),Z5210,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2252,Z6298,Z2252,Z2252⟩,⟨Z3226,(R Z7152 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z512,Z4710,Z512,Z512⟩,⟨Z1504,(R Z5633 u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6599,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R Z7427 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R Z4847 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1827 36),(R Z5847 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2719 49),(R Z6781 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3762,Z7736,Z3762,Z3762⟩⟩,⟨⟨(R u116 Z1012 116),(R Z5007 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2050,Z6083,Z2050,Z2050⟩,⟨(R u90 Z3004 90),(R Z6971 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4504,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1332 90),Z5303,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6434,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3253 127),(R Z7195 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,(R (R Z4745 u72 72) u76 76),Z590,Z590⟩,⟨(R u90 Z1545 90),Z5698,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),Z6671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3561,Z7485,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4884 u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),Z5883,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2801 u86 86) u114 114),Z6835,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3858,Z7758,Z3858,Z3858⟩⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),(R Z5042 u76 76),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨(R Z3093 u52 52),(R Z7002 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1085 22),(R Z5048 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2141,Z6140,Z2141,Z2141⟩,⟨(R u116 Z3108 116),(R Z7017 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5436 u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2304,(R (R Z6466 u92 92) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3258 127),(R Z7233 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4750 u72 72) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5728,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6684,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3582,(R Z7633 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z766 15),(R Z4889 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5935,Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6843,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3864,Z7765,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,Z5125,Z1171,Z1171⟩,⟨Z2157,Z6182,Z2157,Z2157⟩,⟨(R u127 Z3164 127),Z7069,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4638,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,Z5463,Z1401,Z1401⟩,⟨Z2351,Z6519,Z2351,Z2351⟩,⟨(R u127 Z3293 127),(R Z7276 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z697,(R (R Z4777 u72 72) u106 106),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6719 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3654,(R (R Z7660 u92 92) u104 104),Z3654,Z3654⟩⟩,⟨⟨Z917,(R (R Z4914 u76 76) u106 106),Z917,Z917⟩,⟨(R (R u102 Z1976 102) u104 104),Z6007,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6889 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨(R (R Z3976 u72 72) u76 76),Z7793,(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),(R Z5175 u106 106),(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2241,Z6220,Z2241,Z2241⟩,⟨Z3203,(R Z7130 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z447 65),Z4682,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z5587,Z1478,Z1478⟩,⟨Z2390,Z6566,Z2390,Z2390⟩,⟨Z3412,Z7351,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),(R Z4826 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,Z5833,Z1809,Z1809⟩,⟨(R u116 Z2678 116),(R Z6752 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3718,(R Z7698 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z967,(R Z4965 u76 76),Z967,Z967⟩,⟨(R Z2028 u104 104),Z6058,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6930,Z2965,Z2965⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4460,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1273,Z5221,Z1273,Z1273⟩,⟨(R u36 Z2257 36),Z6326,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3233 63),Z7162,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4724,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1515 22),Z5645,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2478,(R Z6636 u104 104),Z2478,Z2478⟩,⟨Z3467,Z7435,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z4855 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5855,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u113 Z2738 113),Z6791,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3774,Z7742,Z3774,Z3774⟩⟩,⟨⟨Z1063,(R Z5030 u76 76),Z1063,Z1063⟩,⟨Z2104,Z6098,Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z6982,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5052 u76 76),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨(R Z3120 u92 92),Z7029,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z247,Z4540,Z247,Z247⟩,⟨Z1343,Z5442,Z1343,Z1343⟩,⟨Z2319,(R Z6476 u92 92),Z2319,Z2319⟩,⟨Z3264,(R Z7241 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),(R Z4757 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5734 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6694,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3596,(R Z7643 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z788 79),(R Z4896 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1958 102),Z5963,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),(R Z6849 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3874,(R Z7776 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1180 u88 88),(R Z5141 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2212,Z6195,Z2212,Z2212⟩,⟨Z3177,Z7081,Z3177,Z3177⟩⟩,⟨⟨(R u24 Z369 24),Z4648,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1411,(R Z5489 u106 106),Z1411,Z1411⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨(R u127 Z3297 127),Z7286,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R Z4782 u72 72),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5821 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6724 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3670,(R Z7674 u92 92),Z3670,Z3670⟩⟩,⟨⟨Z938,(R Z4926 u76 76),Z938,Z938⟩,⟨Z1989,Z6015,Z1989,Z1989⟩,⟨(R u49 Z2930 49),Z6899,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨(R Z3984 u72 72),Z7807,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4360,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1199 24),Z5179,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨Z3218,Z7135,Z3218,Z3218⟩⟩,⟨⟨Z459,Z4694,Z459,Z459⟩,⟨Z1495,Z5600,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6579,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,Z7391,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z732 15),(R Z4835 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5838 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6757 u104 104),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3735,(R Z7712 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z972,(R (R Z4984 u76 76) u106 106),Z972,Z972⟩,⟨(R u36 Z2037 36),Z6064,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z6937,Z2977,Z2977⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4484,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1319 90),Z5262,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2261,Z6336,Z2261,Z2261⟩,⟨(R u63 Z3242 63),Z7169,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4734 u72 72) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,Z5660,Z1529,Z1529⟩,⟨Z2496,Z6655,Z2496,Z2496⟩,⟨Z3495,Z7452,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4876 u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5859,Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3830,(R Z7749 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5034 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2109,Z6110,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6987,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1093 22),Z5089,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2149,Z6154,Z2149,Z2149⟩,⟨(R u63 Z3128 63),(R Z7041 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4552,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1382,Z5451,Z1382,Z1382⟩,⟨Z2338,Z6495,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7251,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4765 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z5739,Z1629,Z1629⟩,⟨(R u113 Z2536 113),Z6699,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3616,(R Z7648 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),Z5986,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R Z6864 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3879,(R Z7781 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5166,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2219,(R Z6206 u104 104),Z2219,Z2219⟩,⟨Z3195,(R Z7112 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4658 u106 106),Z406,Z406⟩,⟨(R Z1416 u26 26),Z5499,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2367,Z6548,Z2367,Z2367⟩,⟨Z3317,Z7296,Z3317,Z3317⟩⟩,⟨⟨Z714,(R Z4802 u72 72),Z714,Z714⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5825,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6731,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3697,(R Z7683 u92 92),Z3697,Z3697⟩⟩,⟨⟨Z948,(R Z4953 u76 76),Z948,Z948⟩,⟨Z2002,Z6030,Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z6907,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4001 u72 72),(R Z7825 u104 104),(R Z4001 u72 72),(R Z4001 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4368,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,Z6254,Z2249,Z2249⟩,⟨Z3223,Z7141,Z3223,Z3223⟩⟩,⟨⟨(R u90 Z491 90),Z4702,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6587,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z7422,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R Z4841 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1822 36),(R Z5844 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z6764,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3759,Z7729,Z3759,Z3759⟩⟩,⟨⟨(R u24 Z987 24),(R Z4991 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u36 Z2047 36),Z6078,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2992,Z6945,Z2992,Z2992⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4498,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1323 90),Z5266,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6410,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3250 127),Z7191,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,(R (R Z4740 u72 72) u76 76),Z585,Z585⟩,⟨(R u90 Z1538 90),(R Z5689 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2504 u104 104),Z6666,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3553,Z7474,Z3553,Z3553⟩⟩,⟨⟨Z758,(R Z4880 u72 72),Z758,Z758⟩,⟨(R Z1896 u38 38),Z5866,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),Z6829,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3848,Z7754,Z3848,Z3848⟩⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),(R (R Z5039 u76 76) u106 106),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R Z2131 u106 106),Z6127,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),Z6997,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨Z2153,Z6167,Z2153,Z2153⟩,⟨(R u127 Z3153 127),Z7049,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u92 92),Z5458,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2345,Z6510,Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z7258 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,(R Z4771 u72 72),Z693,Z693⟩,⟨(R (R Z1657 u88 88) u92 92),Z5747,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6714,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3632,(R Z7654 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5995,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u24 Z2875 24),Z6874,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3883,Z7787,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1191 24),Z5170,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨Z3199,(R Z7117 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),(R Z4672 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,Z5505,Z1456,Z1456⟩,⟨(R u102 Z2382 102),Z6556,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3392,(R Z7338 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z718,(R Z4809 u72 72),Z718,Z718⟩,⟨(R u36 Z1773 36),Z5829,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2633 113),Z6744,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3704,(R Z7690 u104 104),Z3704,Z3704⟩⟩,⟨⟨Z960,(R (R Z4959 u76 76) u106 106),Z960,Z960⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z6913,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4008 u72 72),Z7838,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4444 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1265 90),Z5211,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2253 36),(R Z6302 u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3227,(R Z7153 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z518 15),Z4712,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),(R Z5635 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2454,Z6610,Z2454,Z2454⟩,⟨Z3458,(R Z7429 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),(R Z4851 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1829 36),(R Z5848 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2727 113),Z6782,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3763,Z7737,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5008 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2054 u38 38),Z6084,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6972 u92 92),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4508,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1333 90),Z5305,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6446,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3254 127),Z7197,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R (R Z4746 u72 72) u76 76),Z618,Z618⟩,⟨(R Z1550 u86 86),Z5702,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),Z6674,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,(R Z7573 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4885 u72 72) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),Z5903,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,Z6837,Z2806,Z2806⟩,⟨Z3859,Z7759,Z3859,Z3859⟩⟩,⟨⟨(R u22 Z1081 22),(R Z5043 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2137,Z6134,Z2137,Z2137⟩,⟨Z3094,Z7004,Z3094,Z3094⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1086 22),(R Z5049 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2142,(R Z6144 u104 104),Z2142,Z2142⟩,⟨Z3109,(R Z7020 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z237 65),Z4534,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5439,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2312,(R Z6470 u92 92),Z2312,Z2312⟩,⟨(R u127 Z3260 127),(R Z7236 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4751 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6686,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R (R Z7636 u92 92) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R Z4890 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1955 102),Z5939,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),Z6844,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3866,(R Z7769 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1176 u88 88),Z5134,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2159,(R Z6186 u92 92),Z2159,Z2159⟩,⟨(R u127 Z3165 127),(R Z7070 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4640,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,Z5484,Z1402,Z1402⟩,⟨Z2352,Z6526,Z2352,Z2352⟩,⟨(R u127 Z3294 127),Z7278,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z702,(R Z4778 u72 72),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6720,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3656,(R (R Z7668 u92 92) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z922,(R Z4919 u76 76),Z922,Z922⟩,⟨Z1977,Z6010,Z1977,Z1977⟩,⟨Z2912,Z6891,Z2912,Z2912⟩,⟨(R Z3978 u72 72),(R Z7797 u104 104),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨Z88,Z4354,Z88,Z88⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5176 u106 106),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨Z3209,Z7131,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),Z4684,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5591 u106 106),Z1481,Z1481⟩,⟨(R u102 Z2394 102),Z6567,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),(R Z4827 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),Z5834,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2680 116),Z6753,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3719,Z7701,Z3719,Z3719⟩⟩,⟨⟨Z969,(R Z4979 u76 76),Z969,Z969⟩,⟨Z2029,Z6059,Z2029,Z2029⟩,⟨Z2966,(R Z6934 u92 92),Z2966,Z2966⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4464,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1274,Z5236,Z1274,Z1274⟩,⟨Z2258,Z6330,Z2258,Z2258⟩,⟨(R u63 Z3235 63),Z7165,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4728,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,Z5650,Z1516,Z1516⟩,⟨Z2479,(R Z6640 u104 104),Z2479,Z2479⟩,⟨Z3488,(R Z7437 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R Z4856 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5856,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u113 Z2739 113),(R Z6818 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3823,Z7744,Z3823,Z3823⟩⟩,⟨⟨Z1064,(R Z5031 u76 76),Z1064,Z1064⟩,⟨Z2105,Z6099,Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6983,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4174,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5054 u76 76),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2146,Z6150,Z2146,Z2146⟩,⟨Z3124,Z7032,Z3124,Z3124⟩⟩,⟨⟨(R u22 Z261 22),Z4542,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1349,Z5443,Z1349,Z1349⟩,⟨Z2326,(R Z6479 u92 92),Z2326,Z2326⟩,⟨(R u63 Z3265 63),Z7246,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4760 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6695,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,(R (R Z7645 u92 92) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z794 79),(R Z4897 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),Z5966,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),Z6850,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3875,(R Z7777 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z5144,Z1181,Z1181⟩,⟨Z2214,Z6196,Z2214,Z2214⟩,⟨Z3182,(R Z7107 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u24 Z370 24),(R Z4652 u106 106),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1412,(R Z5490 u106 106),Z1412,Z1412⟩,⟨Z2360,Z6540,Z2360,Z2360⟩,⟨(R u127 Z3298 127),Z7288,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R Z4783 u72 72),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6726,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3680,(R Z7677 u92 92),Z3680,Z3680⟩⟩,⟨⟨Z939,(R (R Z4930 u76 76) u106 106),Z939,Z939⟩,⟨Z1993,Z6016,Z1993,Z1993⟩,⟨(R u49 Z2932 49),Z6902,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3990 u72 72),Z7814,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1202 24),Z5183,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2246,Z6242,Z2246,Z2246⟩,⟨Z3220,Z7136,Z3220,Z3220⟩⟩,⟨⟨Z472,Z4696,Z472,Z472⟩,⟨Z1496,(R Z5601 u106 106),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6582,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7413,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z734 15),(R Z4836 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,(R Z5839 u106 106),Z1817,Z1817⟩,⟨(R u116 (R Z2695 u114 114) 116),Z6759,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3739,(R Z7716 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u24 Z975 24),(R Z4986 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2038,Z6066,Z2038,Z2038⟩,⟨Z2979,(R Z6939 u104 104),Z2979,Z2979⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4488 u106 106),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u90 Z1320 90),Z5263,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2262 36),Z6342,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3247 63),Z7172,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R (R Z4736 u72 72) u76 76),Z579,Z579⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨(R Z2501 u104 104),Z6656,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3496,(R Z7454 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R Z4877 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),Z5863,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R Z6823 u92 92),Z2750,Z2750⟩,⟨Z3831,(R Z7750 u104 104),Z3831,Z3831⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5035 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z6990,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1094 22),Z5091,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2150,Z6155,Z2150,Z2150⟩,⟨(R u63 Z3140 63),Z7043,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4622 u106 106),Z300,Z300⟩,⟨(R Z1388 u92 92),Z5452,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2342,Z6496,Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7252,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4766 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5743,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),Z6710,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,(R Z7650 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4901 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1969 102),Z5990,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),(R Z6867 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3880,Z7782,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5167,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2223,(R Z6208 u104 104),Z2223,Z2223⟩,⟨Z3196,(R Z7113 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R Z4660 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨(R u102 Z2376 102),Z6551,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3319,Z7297,Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z4805 u72 72),Z715,Z715⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6733,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3699,(R Z7684 u92 92),Z3699,Z3699⟩⟩,⟨⟨Z949,(R Z4954 u76 76),Z949,Z949⟩,⟨Z2015,Z6031,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6908,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4003 u72 72),(R Z7829 u104 104),(R Z4003 u72 72),(R Z4003 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4424,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),Z5187,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2250 36),Z6286,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3224,Z7144,Z3224,Z3224⟩⟩,⟨⟨(R u90 Z502 90),Z4704,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1502 22),Z5626,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R Z7423 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R Z4845 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1823 36),(R Z5845 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2700,Z6768,Z2700,Z2700⟩,⟨Z3760,(R Z7734 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u116 Z1000 116),(R Z5000 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u36 Z2048 36),Z6079,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z2995 90),Z6960,(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4500,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1324 90),Z5288,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6430,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3251 127),Z7192,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z587,(R (R Z4743 u72 72) u76 76),Z587,Z587⟩,⟨(R u90 Z1539 90),Z5693,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2505 u104 104),Z6667,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3555,Z7478,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z759 15),(R Z4881 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨(R u102 Z2787 102),Z6830,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3849,Z7755,Z3849,Z3849⟩⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),(R (R Z5040 u76 76) u106 106),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R Z2133 u106 106),Z6130,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z6999,Z3071,Z3071⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1130 24),Z5099,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2154,Z6168,Z2154,Z2154⟩,⟨(R u127 Z3154 127),Z7051,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4632,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2347,Z6511,Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z7260,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,(R Z4772 u72 72),Z694,Z694⟩,⟨Z1659,Z5749,Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6715,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,(R Z7655 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z888 u26 26),(R Z4908 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5996,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2880 u52 52),Z6876,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3885,Z7789,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4344 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1192 24),Z5171,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2237,Z6215,Z2237,Z2237⟩,⟨Z3200,Z7127,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,Z5506,Z1468,Z1468⟩,⟨(R u102 Z2383 102),Z6562,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3393,Z7343,Z3393,Z3393⟩⟩,⟨⟨Z719,(R Z4810 u72 72),Z719,Z719⟩,⟨Z1782,Z5830,Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6746,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3706,Z7693,Z3706,Z3706⟩⟩,⟨⟨Z964,(R Z4962 u76 76),Z964,Z964⟩,⟨(R Z2024 u104 104),Z6050,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6915,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4018 u72 72),Z7839,(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨(R u90 Z1267 90),(R Z5215 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2254,Z6306,Z2254,Z2254⟩,⟨Z3228,(R Z7157 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z519 15),Z4716,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1509 22),Z5638,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2475,Z6611,Z2475,Z2475⟩,⟨Z3460,(R Z7432 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4852 u72 72) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1831 36),(R Z5849 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2731 113),(R Z6786 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3764,Z7739,Z3764,Z3764⟩⟩,⟨⟨Z1023,(R Z5009 u76 76),Z1023,Z1023⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨Z3018,(R Z6973 u92 92),Z3018,Z3018⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4512,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1334 90),Z5307,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2295,(R Z6450 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3255 127),Z7200,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4747 u72 72) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,(R Z5725 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2512 49),Z6675,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3575,(R Z7590 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4886 u72 72) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R Z5907 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),Z6839,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3860,Z7761,Z3860,Z3860⟩⟩,⟨⟨(R u22 Z1082 22),(R Z5044 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2138,Z6135,Z2138,Z2138⟩,⟨(R Z3096 u52 52),Z7007,(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R Z5050 u76 76),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2143,Z6146,Z2143,Z2143⟩,⟨(R u116 Z3111 116),(R Z7021 u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4536,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1339 90),Z5440,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2316,(R Z6471 u92 92),Z2316,Z2316⟩,⟨(R u127 Z3261 127),Z7238,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4753 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6687,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,(R Z7638 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z768 15),(R Z4892 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),Z5955,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),Z6846,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3868,Z7770,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),Z5136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z7077,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4642,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1403,Z5486,Z1403,Z1403⟩,⟨Z2354,Z6530,Z2354,Z2354⟩,⟨(R u127 Z3295 127),Z7279,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z4780 u72 72),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6721,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3661,(R (R Z7671 u92 92) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z935,(R Z4922 u76 76),Z935,Z935⟩,⟨Z1978,Z6011,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6896,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3980 u72 72),(R Z7802 u104 104),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4356,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5177 u106 106),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2243,Z6230,Z2243,Z2243⟩,⟨Z3212,Z7132,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z452 65),Z4688,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z5596,Z1482,Z1482⟩,⟨(R Z2397 u106 106),(R Z6574 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3418,Z7358,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4831 u72 72) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),Z5835,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2682 116),Z6754,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3722,Z7703,Z3722,Z3722⟩⟩,⟨⟨Z970,(R Z4980 u76 76),Z970,Z970⟩,⟨(R u36 Z2035 36),Z6062,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2968,Z6935,Z2968,Z2968⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4468,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1277,Z5245,Z1277,Z1277⟩,⟨(R u36 Z2259 36),Z6331,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3237 63),Z7166,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4732,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1520 22),Z5655,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2492,(R Z6652 u104 104),Z2492,Z2492⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R Z4857 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5857,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u113 Z2743 113),(R Z6819 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3828,Z7747,Z3828,Z3828⟩⟩,⟨⟨Z1069,(R Z5032 u76 76),Z1069,Z1069⟩,⟨Z2107,Z6102,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z6984,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4176,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R Z5056 u76 76),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2147,Z6151,Z2147,Z2147⟩,⟨(R u63 Z3126 63),Z7036,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4544,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1364,Z5446,Z1364,Z1364⟩,⟨Z2327,(R Z6486 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7248,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4761 u72 72) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R Z5737 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z7646 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4898 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1960 102),Z5970,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),Z6851,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3876,(R Z7778 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5145,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2217,Z6198,Z2217,Z2217⟩,⟨Z3188,(R Z7108 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u24 Z372 24),(R Z4654 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1413,(R Z5492 u106 106),Z1413,Z1413⟩,⟨Z2361,(R Z6544 u104 104),Z2361,Z2361⟩,⟨(R u127 Z3299 127),Z7292,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z4800 u72 72),Z710,Z710⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6729,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3686,(R Z7680 u92 92),Z3686,Z3686⟩⟩,⟨⟨Z940,(R Z4934 u76 76),Z940,Z940⟩,⟨Z1999,Z6023,Z1999,Z1999⟩,⟨(R u113 Z2940 113),(R Z6905 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z3992 u72 72),(R Z7819 u104 104),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨(R u36 Z2247 36),(R Z6246 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3221,Z7139,Z3221,Z3221⟩⟩,⟨⟨(R Z483 u26 26),Z4698,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1497,Z5603,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6583,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3436,Z7414,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z735 15),(R Z4837 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1819 36),(R Z5840 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z6760,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3756,(R Z7717 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z978,(R Z4988 u76 76),Z978,Z978⟩,⟨Z2039,Z6067,Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z6941,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4492,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1321 90),Z5264,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2274,Z6346,Z2274,Z2274⟩,⟨(R u127 Z3248 127),Z7183,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,(R (R Z4738 u72 72) u76 76),Z580,Z580⟩,⟨(R u90 Z1532 90),Z5683,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2502 u104 104),Z6658,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3498,Z7459,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R Z4878 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),Z5864,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R Z6827 u92 92),Z2753,Z2753⟩,⟨Z3842,(R Z7752 u104 104),Z3842,Z3842⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,(R Z6122 u92 92),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6994 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1095 22),Z5094,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨(R u127 Z3151 127),Z7047,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4624 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),Z5456,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2343,Z6504,Z2343,Z2343⟩,⟨(R u63 Z3270 63),Z7253,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R Z4767 u72 72),Z671,Z671⟩,⟨(R (R Z1654 u88 88) u92 92),Z5745,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),Z6711,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3619,(R Z7651 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4902 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1970 102),Z5991,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),Z6870,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3881,Z7783,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1188 24),Z5168,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨Z3197,(R Z7114 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),(R Z4664 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5503,Z1452,Z1452⟩,⟨Z2377,Z6552,Z2377,Z2377⟩,⟨Z3324,Z7298,Z3324,Z3324⟩⟩,⟨⟨Z716,(R (R Z4806 u72 72) u106 106),Z716,Z716⟩,⟨(R u36 Z1770 36),Z5827,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6738,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3701,(R Z7687 u92 92),Z3701,Z3701⟩⟩,⟨⟨Z951,(R Z4955 u76 76),Z951,Z951⟩,⟨Z2016,Z6034,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6910 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4004 u72 72),Z7833,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4428,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1262 90),Z5189,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2251 36),Z6290,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3225,Z7146,Z3225,Z3225⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4708,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1503,Z5628,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6597,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R Z7424 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),(R Z4846 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1825 36),(R Z5846 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),Z6780,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3761,Z7735,Z3761,Z3761⟩⟩,⟨⟨(R u116 Z1006 116),(R Z5004 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u36 Z2049 36),Z6082,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z2998 90),Z6969,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4502,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1331 90),Z5299,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6431,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3252 127),Z7193,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R (R (R Z4744 u72 72) u76 76) u106 106),Z588,Z588⟩,⟨Z1542,Z5694,Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z6670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3560,Z7481,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z760 15),(R Z4882 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),Z5870,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),(R Z6832 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3854,Z7757,Z3854,Z3854⟩⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),(R (R Z5041 u76 76) u106 106),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R Z2134 u106 106),Z6131,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),Z7000,(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨Z2155,Z6170,Z2155,Z2155⟩,⟨(R u127 Z3162 127),Z7053,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4634,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,Z5461,Z1399,Z1399⟩,⟨Z2348,Z6512,Z2348,Z2348⟩,⟨(R u127 Z3291 127),Z7263,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z695,(R Z4773 u72 72),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5750,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6716,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R Z7658 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u90 Z904 90),(R Z4910 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6002 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u116 Z2886 116),Z6880,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3886,Z7790,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4348,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z5173 u106 106),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2238,Z6216,Z2238,Z2238⟩,⟨Z3201,Z7128,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),Z4678,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z5507,Z1470,Z1470⟩,⟨(R u102 Z2388 102),Z6563,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3394,Z7344,Z3394,Z3394⟩⟩,⟨⟨Z720,(R Z4811 u72 72),Z720,Z720⟩,⟨Z1783,Z5831,Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3708,Z7695,Z3708,Z3708⟩⟩,⟨⟨Z965,(R Z4963 u76 76),Z965,Z965⟩,⟨(R Z2025 u104 104),(R Z6054 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),Z6916,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4020 u72 72),Z7845,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4456,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u90 Z1268 90),Z5218,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2255,Z6310,Z2255,Z2255⟩,⟨Z3229,Z7158,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z525 15),Z4718,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,Z5639,Z1510,Z1510⟩,⟨Z2476,Z6627,Z2476,Z2476⟩,⟨Z3463,(R Z7433 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R Z4853 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1833 36),Z5853,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2732 113),Z6788,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3765,Z7740,Z3765,Z3765⟩⟩,⟨⟨(R u22 Z1025 22),(R Z5010 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2084,Z6088,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6977 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5431,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2300,(R Z6454 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3256 127),Z7201,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4748 u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5726,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6682,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,(R Z7612 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4887 u72 72) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),Z5915,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z6841 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3861,Z7762,Z3861,Z3861⟩⟩,⟨⟨(R u22 Z1083 22),(R Z5045 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2139,Z6136,Z2139,Z2139⟩,⟨(R u116 Z3099 116),Z7008,(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25063 ok25063)
