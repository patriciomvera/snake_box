import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s24480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548142608) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 7896134310629814681664) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 6174326792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 118753430536248) (lf 3195139) (lf 3195139))) (node (node (lf 10537246859) (lf 1135026961187029008) (lf 10537246859) (lf 10537246859)) (node (lf 35738221912093) (lf 105012755791880) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 7453151215494289850380) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 14496825492) (lf 7895990184446622285868) (lf 14496825492) (lf 14496825492)) (node (lf 48933166964805) (lf 105014769303590) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852679219) (lf 9002812830075578630164) (lf 7852679219) (lf 7852679219)) (lf 3195245)) (node (node (lf 1581217) (lf 963865983540854830) (lf 1581217) (lf 1581217)) (node (lf 62127843434513) (lf 1098986074036666436) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727732084845) (lf 936842186350592042) (lf 68727732084845) (lf 68727732084845)) (lf 864786790463569966))) (node (node (node (lf 1597579) (lf 864786790262095888) (lf 1597579) (lf 1597579)) (node (lf 7852204053) (lf 9298167925027583557696) (lf 7852204053) (lf 7852204053)) (node (lf 16711950553) (lf 107756703383560) (lf 16711950553) (lf 16711950553)) (node (lf 3457297) (lf 891816087560699964) (lf 3457297) (lf 3457297))) (node (node (lf 927837190347636870) (lf 6715398554930970476572) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9298023808194401632412) (lf 115455096930312) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16577781959) (lf 9002812825677532119052) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 1286173) (lf 8043645201829859950636) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 936842187357421610) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712114419) (lf 7969840197942238478356) (lf 16712114419) (lf 16712114419)) (lf 3473785)) (node (node (lf 129204361732267) (lf 9298167915131978907694) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512453668972421186) (lf 1098989367538212938) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056891) (lf 936842188229836842) (lf 1056891) (lf 1056891)) (lf 1135014320695902262))) (node (node (node (lf 2617319431) (lf 864793387331960848) (lf 2617319431) (lf 2617319431)) (node (lf 4362543159) (lf 1135026961187029064) (lf 4362543159) (lf 4362543159)) (node (lf 1567305453124927516) (lf 103361341259784) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 837755297430192156) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922720) (lf 882810539720867852) (lf 140750441922720) (lf 140750441922720)) (node (lf 15772246187) (lf 9002857861673805905932) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 270363) (lf 8265123224305089069100) (lf 270363) (lf 270363)) (node (lf 13960298692) (lf 122608834625592) (lf 13960298692) (lf 13960298692)) (node (lf 16577781943) (lf 9002947938064399990804) (lf 16577781943) (lf 16577781943)) (lf 107214597963811)) (node (node (lf 7315365933) (lf 1116992771199664182) (lf 7315365933) (lf 7315365933)) (node (lf 16443400389) (lf 1098997069152944216) (lf 16443400389) (lf 16443400389)) (node (lf 2056439) (lf 7748569357542543196210) (lf 2056439) (lf 2056439)) (lf 117660831105096))) (node (node (node (lf 10403029131) (lf 123151745351696) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 9298167932724164952142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106389051217826615441096736) (lf 114355383959560) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3424567) (lf 108858899660870) (lf 3424567) (lf 3424567))) (node (node (lf 1237139) (lf 1080949679992668188) (lf 1237139) (lf 1237139)) (node (lf 1459221259480481796) (lf 105013293023252) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 7969939272735994298380) (lf 16175194287) (lf 16175194287)) (lf 3293533)) (node (node (lf 1237135) (lf 7084387489496965791790) (lf 1237135) (lf 1237135)) (node (lf 131405666967751) (lf 103360469106748) (lf 131405666967751) (lf 131405666967751)) (node (lf 17249018073) (lf 891816085010481190) (lf 17249018073) (lf 17249018073)) (lf 878307490923020316)) (node (node (lf 3154485265) (lf 9150449853951027707962) (lf 3154485265) (lf 3154485265)) (node (lf 47834326425623) (lf 81367618715656) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658034753) (lf 107759387836472) (lf 8658034753) (lf 8658034753)) (lf 1080987068958376032)))) (node (node (node (node (lf 90119) (lf 837764092583575568) (lf 90119) (lf 90119)) (node (lf 133053390700723) (lf 9150512907644345892928) (lf 133053390700723) (lf 133053390700723)) (node (lf 1549291054346977352) (lf 882798990016725000) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3318163) (lf 134148203970616) (lf 3318163) (lf 3318163))) (node (node (lf 11610988677) (lf 1117024657037197328) (lf 11610988677) (lf 11610988677)) (node (lf 8389107741) (lf 12818104328) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 666609717912698892) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 3959660571) (lf 9150368781461153497132) (lf 3959660571) (lf 3959660571)) (node (lf 48933166964745) (lf 107758515421222) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 909808493555810324) (lf 16443662547) (lf 16443662547)) (lf 3342701)) (node (node (lf 352291) (lf 1116988373153153070) (lf 352291) (lf 352291)) (node (lf 62128917192721) (lf 108858027245638) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329235005) (lf 1098971775351849002) (lf 68727329235005) (lf 68727329235005)) (lf 1008913530592428078))) (node (node (node (lf 872488965) (lf 981880382318559248) (lf 872488965) (lf 872488965)) (node (lf 11363716799950966112276) (lf 963883575726948424) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 115454224302088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326229) (lf 7969930291925018607676) (lf 3326229) (lf 3326229))) (node (node (lf 5435957261) (lf 7895990175650529263644) (lf 5435957261) (lf 5435957261)) (node (lf 516155) (lf 6376095752) (lf 516155) (lf 516155)) (node (lf 2040049) (lf 936825693676175372) (lf 2040049) (lf 2040049)) (lf 3440975)) (node (node (lf 51131384569869) (lf 9298023798844391161900) (lf 51131384569869) (lf 51131384569869)) (node (lf 15772278987) (lf 105015306289202) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543)) (lf 3219847)) (node (node (lf 129204361715851) (lf 837769591081353270) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 122609505894480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1007735) (lf 891810587452309554) (lf 1007735) (lf 1007735)) (lf 981891933633462330))) (node (node (node (lf 13355901063) (lf 1116994970222805008) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 1117024657037197384) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 972885277557686280) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 972885278900027460) (lf 3309867) (lf 3309867))) (node (node (lf 1946329107) (lf 9297996768450533867548) (lf 1946329107) (lf 1946329107)) (node (lf 614467) (lf 909804096918732812) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 882782500026875916) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178841)) (node (node (lf 221199) (lf 9150593961442522431532) (lf 221199) (lf 221199)) (node (lf 13557596300) (lf 6376095800) (lf 13557596300) (lf 13557596300)) (node (lf 70926621122649) (lf 1098959680724238356) (lf 70926621122649) (lf 70926621122649)) (lf 107215269134352)) (node (node (lf 11611234445) (lf 9150548930943806783542) (lf 11611234445) (lf 11611234445)) (node (lf 14564237461) (lf 134153237332060) (lf 14564237461) (lf 14564237461)) (node (lf 2023647) (lf 1098976173398786098) (lf 2023647) (lf 2023647)) (lf 136352529055816))) (node (node (node (lf 13624369291) (lf 963883575726948368) (lf 13624369291) (lf 13624369291)) (node (lf 1548349) (lf 8855446079352376918102) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 115454895603720) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 1098989367538188362) (lf 3391803) (lf 3391803))) (node (node (lf 12282159251) (lf 8265123215508996046876) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848834) (lf 891794096455729172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911023) (lf 9002983962463372509196) (lf 16040911023) (lf 16040911023)) (lf 3408225)) (node (node (lf 1826959) (lf 8855274920576303972398) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 891820484734795844) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615675) (lf 972885277557686310) (lf 8389615675) (lf 8389615675)) (lf 1008913529384468508)) (node (node (lf 7583686673) (lf 1116994970222919738) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215052822) (lf 909808493555515400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249050873) (lf 108858899480632) (lf 17249050873) (lf 17249050873)) (lf 1135039060579942512)))) (node (node (node (node (lf 1106053) (lf 963864884028997648) (lf 1106053) (lf 1106053)) (node (lf 4094107699) (lf 9150548936441364922432) (lf 4094107699) (lf 4094107699)) (node (lf 16711885015) (lf 97860293378056) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 7674728343549600366652) (lf 3293449) (lf 3293449))) (node (node (lf 3154255887) (lf 6715389547731715719196) (lf 3154255887) (lf 3154255887)) (node (lf 139100906021037) (lf 105015306240008) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693637) (lf 972854491231862796) (lf 7315693637) (lf 7315693637)) (lf 3260743)) (node (node (lf 10537361547) (lf 8264961094718503436332) (lf 10537361547) (lf 10537361547)) (node (lf 48933703852041) (lf 134153237332006) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846315731) (lf 81370034929684) (lf 16846315731) (lf 16846315731)) (lf 3228021)) (node (node (lf 10847144907794593103878) (lf 8855401021365870575662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078722576) (lf 1098987168514957382) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139105067245757) (lf 7674692304856976687146) (lf 139105067245757) (lf 139105067245757)) (lf 878307492667850806))) (node (node (node (lf 4630618117) (lf 1135002771930857488) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855654) (lf 1117005965339246664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 134148203675656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490077) (lf 972880879779774524) (lf 3490077) (lf 3490077))) (node (node (lf 82209907356971112272592904) (lf 9150368772665060474908) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564859) (lf 134148203995144) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 76973062160396) (lf 8255283307) (lf 8255283307)) (lf 3211601)) (node (node (lf 85837127663781805736230924) (lf 1080958476085690412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 972882534818578482) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 7969885233938512265236) (lf 7986667575) (lf 7986667575)) (lf 3506557)) (node (node (lf 1053944578930204810) (lf 8043645207327418089526) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16309248211) (lf 122609640112210) (lf 16309248211) (lf 16309248211)) (node (lf 974943) (lf 9002857882564526833714) (lf 974943) (lf 974943)) (lf 927848738507571264))) (node (node (node (lf 1188959098322862084) (lf 981890277923356688) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 94905178124558541550665770) (lf 8265105228598277226574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 972886377069330440) (lf 778319) (lf 778319)) (node (lf 3309873) (lf 7969903275824812474438) (lf 3309873) (lf 3309873))) (node (node (lf 10537312403) (lf 8043645193033766928412) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 972854491702034444) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 9002902897670079692812) (lf 7584211023) (lf 7584211023)) (lf 3342681)) (node (node (lf 1319067) (lf 6863008546213539004462) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 882810542942093372) (lf 61028197556295) (lf 61028197556295)) (node (lf 113643749955258445950812216) (lf 103358120001574) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119859854393360)) (node (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 118761350267028) (lf 666609712007053320) (lf 118761350267028) (lf 118761350267028)) (node (lf 9445859000902036996286) (lf 972880879511109688) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1135020368882270286))) (node (node (node (lf 15944059559947) (lf 1117005965339246608) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311931) (lf 8855446081551400173658) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 118754504278024) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 972891874896052304) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 9150593952646429409308) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 945837291984273428) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211053) (lf 81367618863124) (lf 7584211053) (lf 7584211053)) (lf 3514795)) (node (node (lf 4362346525) (lf 7600923345159537033262) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125265038) (lf 936856481008582724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599003) (lf 114356457701414) (lf 16980599003) (lf 16980599003)) (lf 878307491996762156)) (node (node (lf 7583834129) (lf 9298276008120105762874) (lf 7583834129) (lf 7583834129)) (node (lf 135804116164807) (lf 81370034634760) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018097) (lf 945870276460675128) (lf 17249018097) (lf 17249018097)) (lf 837755296490422288)))) (node (node (node (node (lf 1138823) (lf 1116987273641295888) (lf 1138823) (lf 1138823)) (node (lf 7852236851) (lf 9150566950839874437184) (lf 7852236851) (lf 7852236851)) (node (lf 16711885015) (lf 936846584397053960) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 7453376421863937851452) (lf 3244301) (lf 3244301))) (node (node (lf 13892706443) (lf 8264916049926136627228) (lf 13892706443) (lf 13892706443)) (node (lf 139100905906333) (lf 107764957872136) (lf 139100905906333) (lf 139100905906333)) (node (lf 1958119) (lf 7674611223571009454092) (lf 1958119) (lf 1958119)) (lf 3457353)) (node (node (lf 14698111123) (lf 8855274919476792344620) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 105014769418282) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 7305757411287486660628) (lf 2007157) (lf 2007157)) (lf 3375481)) (node (node (lf 90068884478223274941366282) (lf 9150566940944269787182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 972888576562495562) (lf 16175079633) (lf 16175079633)) (node (lf 1153060609606975676) (lf 7969876238833885413418) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 981891933365026870))) (node (node (node (lf 1220741) (lf 1008906378532012048) (lf 1220741) (lf 1220741)) (node (lf 104465887019158) (lf 1080981565829988424) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332555816989) (lf 936852081955274760) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522847) (lf 7674737355146901635140) (lf 3522847) (lf 3522847))) (node (node (lf 5570453523) (lf 8264961085922410414108) (lf 5570453523) (lf 5570453523)) (node (lf 4362575929) (lf 105012756004876) (lf 4362575929) (lf 4362575929)) (node (lf 16040943819) (lf 7674692288364302270476) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 846764701413228692) (lf 8855364991469339918380) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14027415749) (lf 1098976173398679602) (lf 14027415749) (lf 14027415749)) (node (lf 16712130743) (lf 9002920916466635718676) (lf 16712130743) (lf 16712130743)) (lf 3408255)) (node (node (lf 3020251149) (lf 9298023804341949300790) (lf 3020251149) (lf 3020251149)) (node (lf 8929206034056095482002) (lf 118753631895640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105591) (lf 9002893911361545863218) (lf 2105591) (lf 2105591)) (lf 1080971125838446656))) (node (node (node (lf 2885787659) (lf 1135012667535654928) (lf 2885787659) (lf 2885787659)) (node (lf 103916399648923) (lf 8855419053356566134862) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 111057922768904) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 9002947965552190685254) (lf 3424565) (lf 3424565))) (node (node (lf 10537312389) (lf 9298023790048298139676) (lf 10537312389) (lf 10537312389)) (node (lf 1459221259681833026) (lf 1098983321835044876) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7449731119) (lf 7969930265536739541004) (lf 7449731119) (lf 7449731119)) (lf 3178845)) (node (node (lf 1826977) (lf 8264961095818015064110) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929432590) (lf 936852082962071612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130805) (lf 6174474278) (lf 16712130805) (lf 16712130805)) (lf 138546787147792)) (node (node (lf 130854635823274) (lf 7600923351756606799930) (lf 130854635823274) (lf 130854635823274)) (node (lf 48934106587207) (lf 972854491231649800) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067553) (lf 891820483057057848) (lf 8658067553) (lf 8658067553)) (lf 1117010368419266646))) (node (node (node (lf 9887652997286160605194) (lf 1080981565829988368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723570860061) (lf 9298276025712291807322) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 134148204101640) (lf 942181) (lf 942181)) (node (lf 3506497) (lf 1098992666073071696) (lf 3506497) (lf 3506497))) (node (node (lf 118757994446996) (lf 6715398563727063498796) (lf 118757994446996) (lf 118757994446996)) (node (lf 1035941177349128326) (lf 122605479362580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952529) (lf 9002776801278559600660) (lf 17248952529) (lf 17248952529)) (lf 3228003)) (node (node (lf 6510092321) (lf 8855301942174068244526) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434569) (lf 107758515617860) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250203) (lf 801734195918815274) (lf 16846250203) (lf 16846250203)) (lf 1080971124496269356)) (node (node (lf 1466419) (lf 1008911876090298432) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 103358119854088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952513) (lf 1098992666072973368) (lf 17248952513) (lf 17248952513)) (lf 963856087935844368))))) (node (node (node (node (node (lf 90117) (lf 1134992876326060048) (lf 90117) (lf 90117)) (node (lf 133602945163411) (lf 8043708263219759530048) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882121) (lf 7248068616) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 118754504278072) (lf 3219847) (lf 3219847))) (node (node (lf 11610988683) (lf 1080987063388209168) (lf 11610988683) (lf 11610988683)) (node (lf 68723839311901) (lf 76972189384712) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 7674512144379207122956) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 1269787) (lf 8043564137036567134252) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 105015306240038) (lf 40136939708425) (lf 40136939708425)) (node (lf 7718199347) (lf 846758097833099284) (lf 7718199347) (lf 7718199347)) (lf 3244397)) (node (node (lf 1843361) (lf 981880382318772270) (lf 1843361) (lf 1843361)) (node (lf 62128917192777) (lf 1098986069003329604) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727732019293) (lf 972870983906426922) (lf 68727732019293) (lf 68727732019293)) (lf 878307492130979886))) (node (node (node (lf 1597587) (lf 95662343831568) (lf 1597587) (lf 1597587)) (node (lf 7852236821) (lf 9150666030031676768320) (lf 7852236821) (lf 7852236821)) (node (lf 1794139) (lf 108856349229064) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7969903270327254335548) (lf 3178773) (lf 3178773))) (node (node (lf 1140973577) (lf 7084333436405832597532) (lf 1140973577) (lf 1140973577)) (node (lf 1135011022429847708) (lf 122609640030216) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16712081639) (lf 846753699786588172) (lf 16712081639) (lf 16712081639)) (lf 3293515)) (node (node (lf 33537050976269) (lf 8265006130714777223212) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519691862294538) (lf 972882534281707562) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980549875) (lf 846758099980615700) (lf 16980549875) (lf 16980549875)) (lf 3506553)) (node (node (lf 102815948431499) (lf 9150666020136072118318) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470404365078690807826) (lf 945870277333106768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1056887) (lf 972870985248866346) (lf 1056887) (lf 1056887)) (lf 878307492936286266))) (node (node (node (lf 4764803079) (lf 102259413696528) (lf 4764803079) (lf 4764803079)) (node (lf 8120639543) (lf 1080987063388209224) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861148) (lf 1098981670956531720) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162411) (lf 936856481880997956) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 8264979100320919928860) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 882782499154460684) (lf 1597507) (lf 1597507)) (node (lf 1126030764498567338) (lf 7305793435686459179020) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3473751)) (node (node (lf 270359) (lf 8855419034664868462636) (lf 270359) (lf 270359)) (node (lf 114362766885004) (lf 111057050353720) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871)) (lf 107212852920336)) (node (node (lf 7315234829) (lf 1135007169977581622) (lf 7315234829) (lf 7315234829)) (node (lf 14161584277) (lf 1098997064119607384) (lf 14161584277) (lf 14161584277)) (node (lf 2056431) (lf 7969930286427460468786) (lf 2056431) (lf 2056431)) (lf 119859854393416))) (node (node (node (lf 11476770955) (lf 131948912115728) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150620029082) (lf 8265123247394833252438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 114356457701384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3506487) (lf 936859780415881290) (lf 3506487) (lf 3506487))) (node (node (lf 1237127) (lf 1116978477548503068) (lf 1237127) (lf 1237127)) (node (lf 1613957) (lf 860290892853379092) (lf 1613957) (lf 1613957)) (node (lf 16040943823) (lf 9002956940865608237068) (lf 16040943823) (lf 16040943823)) (lf 3342685)) (node (node (lf 1564823) (lf 837765193034842158) (lf 1564823) (lf 1564823)) (node (lf 114912858267791) (lf 105015977803836) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410315284696) (lf 936852081955274790) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 107212853280796)) (node (node (lf 7583686701) (lf 9298023806540972556346) (lf 7583686701) (lf 7583686701)) (node (lf 65426781003799) (lf 846758097832804360) (lf 65426781003799) (lf 65426781003799)) (node (lf 8657969249) (lf 1098986069003108408) (lf 8657969249) (lf 8657969249)) (lf 1117015865977405536)))) (node (node (node (node (lf 155655) (lf 864785690750451728) (lf 155655) (lf 155655)) (node (lf 133053122240658) (lf 9298086860234290741312) (lf 133053122240658) (lf 133053122240658)) (node (lf 1549304248956297302) (lf 936842186350477320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211529) (lf 134148204101688) (lf 3211529) (lf 3211529))) (node (node (lf 11611119757) (lf 1135039055815114768) (lf 11611119757) (lf 11611119757)) (node (lf 106115557187757) (lf 6375653384) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 9002677717688710758412) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 6107144219) (lf 9297942734051098345516) (lf 6107144219) (lf 6107144219)) (node (lf 48933703852101) (lf 12818546726) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662515) (lf 936830091722686484) (lf 16443662515) (lf 16443662515)) (lf 3285391)) (node (node (lf 1417349) (lf 1135002771931070510) (lf 1417349) (lf 1417349)) (node (lf 12396716473473078771784) (lf 122608834805830) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68726792364093) (lf 7231970447087142141994) (lf 68726792364093) (lf 68726792364093)) (lf 1080971124630487086))) (node (node (node (lf 1409359877) (lf 1008901980485435408) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 981897974504865864) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 118753161838600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 936852082760745020) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 8043564128240474112028) (lf 2214731785) (lf 2214731785)) (node (lf 516151) (lf 14966030344) (lf 516151) (lf 516151)) (node (lf 16644964582) (lf 945832893065134092) (lf 16644964582) (lf 16644964582)) (lf 3457359)) (node (node (lf 85837127537679366701088780) (lf 927836086473392172) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893197963) (lf 860290894866645042) (lf 13893197963) (lf 13893197963)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479)) (lf 3375485)) (node (node (lf 837765199746654346) (lf 864791188845625398) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698602707) (lf 114356457824336) (lf 14698602707) (lf 14698602707)) (node (lf 1007711) (lf 936846584397103154) (lf 1007711) (lf 1007711)) (lf 1008913531397734458))) (node (node (node (lf 108861718642823) (lf 105557948629008) (lf 108861718642823) (lf 108861718642823)) (node (lf 33539064487979) (lf 1135039055815114824) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 107758314094600) (lf 794719) (lf 794719)) (node (lf 3326251) (lf 9002983993249698086980) (lf 3326251) (lf 3326251))) (node (node (lf 1243008891726479364) (lf 864776895194464284) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 680003) (lf 936825694683004940) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 7674737324360576057356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211609)) (node (node (lf 778267) (lf 9298167914032467279916) (lf 778267) (lf 778267)) (node (lf 13960249484) (lf 12818677816) (lf 13960249484) (lf 13960249484)) (node (lf 66528305946681) (lf 1098959680724369428) (lf 66528305946681) (lf 66528305946681)) (lf 13086818320)) (node (node (lf 103915460059277) (lf 8265123229802647207990) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443449493) (lf 134148203995228) (lf 16443449493) (lf 16443449493)) (node (lf 2023615) (lf 882808885621522488) (lf 2023615) (lf 2023615)) (lf 138551552344136))) (node (node (node (lf 13624500363) (lf 981897974504865808) (lf 13624500363) (lf 13624500363)) (node (lf 4362575931) (lf 9150593984532266614870) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909264) (lf 115455969345544) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440955) (lf 945870277131780176) (lf 3440955) (lf 3440955))) (node (node (lf 14429642899) (lf 8855419025868775440412) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 1004411578487455764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040714415) (lf 76973062455308) (lf 16040714415) (lf 16040714415)) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 9150422825756193669166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297862) (lf 1004411581708681284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255135803) (lf 936857579513495590) (lf 8255135803) (lf 8255135803)) (lf 1116999920441557020)) (node (node (lf 4362444817) (lf 1135009369000837178) (lf 4362444817) (lf 4362444817)) (node (lf 119311441748167) (lf 936830091722391560) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050865) (lf 1098987168514752568) (lf 17249050865) (lf 17249050865)) (lf 1135043458626453624)))) (node (node (node (node (lf 1138821) (lf 981879282806915088) (lf 1138821) (lf 1138821)) (node (lf 3825623061) (lf 9298122889031309770816) (lf 3825623061) (lf 3825623061)) (node (lf 1777879) (lf 846774590507466760) (lf 1777879) (lf 1777879)) (node (lf 3326217) (lf 7969876248729490063420) (lf 3326217) (lf 3326217))) (node (node (lf 5301739535) (lf 7084324429206577840156) (lf 5301739535) (lf 5301739535)) (node (lf 106115557073053) (lf 12818251784) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 1098955282677284876) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 12550643867) (lf 8855256905078282829868) (lf 12550643867) (lf 12550643867)) (node (lf 12101460473106039095364) (lf 134148203995174) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16846315699) (lf 81371108671508) (lf 16846315699) (lf 16846315699)) (lf 3277173)) (node (node (lf 10847144912192639614982) (lf 9150548926545760272430) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206735) (lf 1099000917913403462) (lf 15101206735) (lf 15101206735)) (node (lf 141304224719037) (lf 7969840210036866383914) (lf 141304224719037) (lf 141304224719037)) (lf 107214598111286))) (node (node (node (lf 4630683653) (lf 864791188308672528) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855638) (lf 1135020364117164104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 882808885621522440) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522845) (lf 972880880853516348) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 9297942725255005323292) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 134155384815624) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1098955282677432332) (lf 7315742795) (lf 7315742795)) (lf 3244369)) (node (node (lf 103914386137229) (lf 1116987273641525292) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509461643) (lf 105015306584114) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712130803) (lf 9002902902068126203924) (lf 16712130803) (lf 16712130803)) (lf 3539325)) (node (node (lf 1053944579064422538) (lf 8265006136212335362102) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14698569875) (lf 115455969452114) (lf 14698569875) (lf 14698569875)) (node (lf 909407) (lf 7305793456577180106802) (lf 909407) (lf 909407)) (lf 963877535526600768))) (node (node (node (lf 9740205138888510980100) (lf 1008911876090232848) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124558541550665754) (lf 8855401038958056620110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 108857825738760) (lf 1843423) (lf 1843423)) (node (lf 3326257) (lf 7748569368537659473990) (lf 3326257) (lf 3326257))) (node (node (lf 10537312389) (lf 8265006121918684200988) (lf 10537312389) (lf 10537312389)) (node (lf 1728707) (lf 76972190040076) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 7969903243938975268876) (lf 7584210991) (lf 7584210991)) (lf 3359067)) (node (node (lf 1319063) (lf 7084369475098456277038) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 882808887433527356) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872496543863466033208) (lf 107756703383590) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 123158389325840)) (node (node (lf 3154468903) (lf 9298167919530025418806) (lf 3154468903) (lf 3154468903)) (node (lf 134154915823764) (lf 76969572139016) (lf 134154915823764) (lf 134154915823764)) (node (lf 2105473) (lf 103360267518008) (lf 2105473) (lf 2105473)) (lf 981902379597906006))) (node (node (node (lf 15944059559941) (lf 1135020364117164048) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094124061) (lf 9150593986731289870426) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397715736690848) (lf 1098997064119549960) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375425) (lf 972891875969794128) (lf 3375425) (lf 3375425))) (node (node (lf 14563860629) (lf 9298167905236374257692) (lf 14563860629) (lf 14563860629)) (node (lf 118211393151111) (lf 972882532805312532) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194641) (lf 846758097832951828) (lf 7584194641) (lf 7584194641)) (lf 3539297)) (node (node (lf 6509830173) (lf 7896071250339426730030) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 945863686705791044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 1098992666072973350) (lf 16980598971) (lf 16980598971)) (lf 107213927022636)) (node (node (lf 1369155863667130412) (lf 927847081589669952) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 9076798002144061571270) (lf 81371108376584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018081) (lf 972891874627551288) (lf 17249018081) (lf 17249018081)) (lf 864776894657298448)))) (node (node (node (node (lf 1204359) (lf 1135001672419213328) (lf 1204359) (lf 1204359)) (node (lf 7852154901) (lf 9298140903429819285568) (lf 7852154901) (lf 7852154901)) (node (lf 16711950553) (lf 972875381952888840) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 7674737350748855124028) (lf 3260685) (lf 3260685))) (node (node (lf 11745222791) (lf 8855211860285916020764) (lf 11745222791) (lf 11745222791)) (node (lf 864795044787617948) (lf 107758515421192) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2023655) (lf 7969759128750899150860) (lf 2023655) (lf 2023655)) (lf 3162443)) (node (node (lf 12550627467) (lf 864785691287486508) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 882810541734133802) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389599349) (lf 7453331363877431509012) (lf 8389599349) (lf 8389599349)) (lf 3408249)) (node (node (lf 90068884532266470469812234) (lf 9298140893534214635566) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131956429430990) (lf 111057050501194) (lf 131956429430990) (lf 131956429430990)) (node (lf 140754468946108) (lf 7969885246033140170794) (lf 140754468946108) (lf 140754468946108)) (lf 1008913531129298998))) (node (node (node (lf 13221666949) (lf 1080963973643681808) (lf 13221666949) (lf 13221666949)) (node (lf 135252682399922) (lf 1135024762163740744) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725718605853) (lf 945859281344233480) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162407) (lf 7969885260326791331908) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 9150404801462079504412) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268288241696) (lf 76972189597708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 7969840193544191967244) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 846764701413228684) (lf 8265105209906579554348) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14027415693) (lf 105015977410616) (lf 14027415693) (lf 14027415693)) (node (lf 16577880279) (lf 7748569341049868779540) (lf 16577880279) (lf 16577880279)) (lf 3441023)) (node (node (lf 7315234859) (lf 927841584031531062) (lf 7315234859) (lf 7315234859)) (node (lf 14564352197) (lf 122610042765400) (lf 14564352197) (lf 14564352197)) (node (lf 2105583) (lf 7674737345251296985138) (lf 2105583) (lf 2105583)) (lf 1116999922857476160))) (node (node (node (lf 5033271307) (lf 113254932742160) (lf 5033271307) (lf 5033271307)) (node (lf 138001394393267) (lf 9298140911126400680014) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1098989367538040840) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 972886377337913414) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 927827290380369948) (lf 1237015) (lf 1237015)) (node (lf 1459205866317692932) (lf 1098955282677751820) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175194347) (lf 936825694481678348) (lf 16175194347) (lf 16175194347)) (lf 3195229)) (node (node (lf 1269911) (lf 8855256906177794457646) (lf 1269911) (lf 1269911)) (node (lf 114912858300615) (lf 972882535489667132) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130777) (lf 7248216102) (lf 16712130777) (lf 16712130777)) (lf 138551552344080)) (node (node (lf 1071961176664260750) (lf 7896071256936496496698) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 76971988058120) (lf 65426915254355) (lf 65426915254355)) (node (lf 8658067521) (lf 909834881834975288) (lf 8658067521) (lf 8658067521)) (lf 1135024766928781398))) (node (node (node (lf 9887652997285959254020) (lf 1117010363385823248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362575917) (lf 9150666047623862812768) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 666609714423037964) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 1098992666073202768) (lf 3522881) (lf 3522881))) (node (node (lf 118757994446996) (lf 6862972516317008347180) (lf 118757994446996) (lf 118757994446996)) (node (lf 1035945575395639430) (lf 81371108990996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663541456) (lf 801722101290909716) (lf 140753663541456) (lf 140753663541456)) (lf 3260771)) (node (node (lf 1319069) (lf 9150449847353957941294) (lf 1319069) (lf 1319069)) (node (lf 44535523123217) (lf 122608700588100) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250171) (lf 9002812842170206535722) (lf 16846250171) (lf 16846250171)) (lf 1116999921515298860)) (node (node (lf 3959873587) (lf 1080969471201968192) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 107756703236104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 972892974139195448) (lf 17248821441) (lf 17248821441)) (lf 981870486713761808))))) (node (node (node (node (node (lf 155653) (lf 783720896249823248) (lf 155653) (lf 155653)) (node (lf 133603213598867) (lf 8265069192104676802624) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769417) (lf 93462246801416) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 1098997064119550008) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049477) (lf 1117015860944044048) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 122604941836296) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 7748299120674179547148) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 1946378259) (lf 8264925065921484406828) (lf 1946378259) (lf 1946378259)) (node (lf 48933703852103) (lf 105015977410598) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577896691) (lf 882786895388934164) (lf 16577896691) (lf 16577896691)) (lf 3260781)) (node (node (lf 15101075617) (lf 1008901980485648430) (lf 15101075617) (lf 15101075617)) (node (lf 53331750363153) (lf 936857580520210502) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329366109) (lf 93464662835242) (lf 68727329366109) (lf 68727329366109)) (lf 107214061240366))) (node (node (node (lf 873778601320824964) (lf 927837185984806928) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1387141674337452052) (lf 9298239982621621616704) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 51133398278219) (lf 111055640920072) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195157) (lf 909830484996472892) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 783712101901647900) (lf 1140957193) (lf 1140957193)) (node (lf 1135012671898615964) (lf 118760074313736) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1974503) (lf 882782497342423052) (lf 1974503) (lf 1974503)) (lf 3342667)) (node (node (lf 51129237020685) (lf 8855301941074556616748) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 93464864456746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980582645) (lf 846758101054357524) (lf 16980582645) (lf 16980582645)) (lf 3539321)) (node (node (lf 129205167038635) (lf 9298239972726016966702) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470512451469747699730) (lf 972891875097378896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1056879) (lf 846774590507515954) (lf 1056879) (lf 1056879)) (lf 107214866546746))) (node (node (node (lf 4765048839) (lf 1008908577555300368) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 1117015860944044104) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 891820483057057800) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195179) (lf 9002947964452679057476) (lf 3195179) (lf 3195179))) (node (node (lf 14161436819) (lf 8855274910680699322396) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 1004410478438940684) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 7674728317161321299980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490135)) (node (node (lf 270351) (lf 9298140892434703007788) (lf 270351) (lf 270351)) (node (lf 114362766885004) (lf 118760074313784) (lf 114362766885004) (lf 114362766885004)) (node (lf 9150697582724241866934) (lf 9002983966861419020308) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107213926793232)) (node (node (lf 59927477723149) (lf 8265069186607118663734) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400341) (lf 7248535644) (lf 16443400341) (lf 16443400341)) (node (lf 2056383) (lf 9002947954557074407474) (lf 2056383) (lf 2056383)) (lf 123158389325896))) (node (node (node (lf 13624254603) (lf 136347495497744) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 1098992666072973320) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522871) (lf 972888576361168970) (lf 3522871) (lf 3522871))) (node (node (lf 1499287) (lf 1134992876326420508) (lf 1499287) (lf 1499287)) (node (lf 1630279) (lf 882810540257738772) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 972854491500707852) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 1826967) (lf 7896044228741662457902) (lf 1826967) (lf 1826967)) (node (lf 131405666967695) (lf 1098983325056270396) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056315) (lf 103361341259814) (lf 2056315) (lf 2056315)) (lf 963877533110681628)) (node (node (lf 4362461201) (lf 1008908577555415098) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151174) (lf 882786895388639240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8657969217) (lf 936857579513495608) (lf 8657969217) (lf 8657969217)) (lf 1135030264486920288)))) (node (node (node (node (lf 155659) (lf 94562832187408) (lf 155659) (lf 155659)) (node (lf 133053390676114) (lf 8265105220901695832128) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549304248486510664) (lf 972870983906312200) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227913) (lf 7305793462074738245692) (lf 3227913) (lf 3227913))) (node (node (lf 774704907278172292) (lf 1135043453861691408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115557187741) (lf 14965587976) (lf 106115557187741) (lf 106115557187741)) (node (lf 133056612319426) (lf 846753699786440716) (lf 133056612319426) (lf 133056612319426)) (lf 3211591)) (node (node (lf 6107389979) (lf 7084369473998944649260) (lf 6107389979) (lf 6107389979)) (node (lf 44535120437257) (lf 14966030374) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577880275) (lf 945837291111645204) (lf 16577880275) (lf 16577880275)) (lf 3457393)) (node (node (lf 1409156) (lf 9150512897748741242926) (lf 1409156) (lf 1409156)) (node (lf 12396644407632502259728) (lf 108858899685446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 114852675792889672658288700) (lf 7305757423382114566186) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116999921649516590))) (node (node (node (lf 4630585349) (lf 1080959575597105168) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 1008919572671742024) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 6174474248) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391773) (lf 936852083834486844) (lf 3391773) (lf 3391773))) (node (node (lf 5435957257) (lf 8264925057125391384604) (lf 5435957257) (lf 5435957257)) (node (lf 516143) (lf 7248535560) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 972854491232010252) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 85837127663781805736280084) (lf 963864884029227052) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772377291) (lf 882810542271004722) (lf 15772377291) (lf 15772377291)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447)) (lf 3391869)) (node (node (lf 1053944579064430763) (lf 7600923349557583544374) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16309215443) (lf 1098992666073096272) (lf 16309215443) (lf 16309215443)) (node (lf 1007679) (lf 1098976173398360114) (lf 1007679) (lf 1007679)) (lf 1135014320964337722))) (node (node (node (lf 40133315338247) (lf 927847081589604368) (lf 40133315338247) (lf 40133315338247)) (node (lf 67623924949019) (lf 1135043453861691464) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 107759387836424) (lf 778331) (lf 778331)) (node (lf 3211569) (lf 107759388033092) (lf 3211569) (lf 3211569))) (node (node (lf 10537312403) (lf 7600923335263932383260) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 945832893937762316) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 7969885229540465754124) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227993)) (node (node (lf 188431) (lf 9150666019036560490540) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 134153237332024) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515480) (lf 936846584397053990) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 113262784528400)) (node (node (lf 12684992653) (lf 9150566945342316298294) (lf 12684992653) (lf 12684992653)) (node (lf 16443285653) (lf 134155384815708) (lf 16443285653) (lf 16443285653)) (node (lf 1958111) (lf 891816085010481208) (lf 1958111) (lf 1958111)) (lf 1008919579315667022))) (node (node (node (lf 7453250302387237781643) (lf 1008919572671741968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738222026797) (lf 9298167937122211463254) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976446263456) (lf 1098993765584617480) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506491) (lf 945870278205522000) (lf 3506491) (lf 3506491))) (node (node (lf 12282159239) (lf 9150566931048665137180) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 909808494965243924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855513644349823500462) (lf 1098955282677727244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)) (node (node (lf 1318945) (lf 9297996778346138517550) (lf 1318945) (lf 1318945)) (node (lf 8191291231262545068174) (lf 909834889686761540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599027) (lf 972886377069330470) (lf 16980599027) (lf 16980599027)) (lf 1135014318951071772)) (node (node (lf 7583834157) (lf 8265123232001670463546) (lf 7583834157) (lf 7583834157)) (node (lf 135804250415303) (lf 945837291111350280) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050849) (lf 972888576092618808) (lf 17249050849) (lf 17249050849)) (lf 774704900767711248)))) (node (node (node (node (lf 1204357) (lf 1008900880973791248) (lf 1204357) (lf 1204357)) (node (lf 7852204083) (lf 8265123235300205346880) (lf 7852204083) (lf 7852204083)) (node (lf 136904298930391) (lf 882803388063301640) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 882808888305942588) (lf 3178765) (lf 3178765))) (node (node (lf 5301985295) (lf 774704902646890524) (lf 5301985295) (lf 5301985295)) (node (lf 139101174472877) (lf 14965735432) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 765688906225369100) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 14698127515) (lf 9150404810258172526636) (lf 14698127515) (lf 14698127515)) (node (lf 12101424440460528091144) (lf 134155384815654) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16309182643) (lf 1098959680723943444) (lf 16309182643) (lf 16309182643)) (lf 3309941)) (node (node (lf 1400875) (lf 9298122879135705120814) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 936859779543466058) (lf 16174948559) (lf 16174948559)) (node (lf 140754468946164) (lf 846770195682263082) (lf 140754468946164) (lf 140754468946164)) (lf 927848737836482614))) (node (node (node (lf 10000375941) (lf 100060390408208) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407757334) (lf 981902372551442504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 891816085010481160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359007) (lf 1098981670956793916) (lf 3359007) (lf 3359007))) (node (node (lf 3422724115) (lf 7084369465202851627036) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 860268902083624972) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 7231970430594467725324) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 6936696433977169445004) (lf 1135001672419442732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314768011) (lf 122607492628530) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130791) (lf 7674755343157132083220) (lf 16712130791) (lf 16712130791)) (lf 3359103)) (node (node (lf 1417261) (lf 8855301946572114755638) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1098993765584724050) (lf 133605361377491) (lf 133605361377491)) (node (lf 115457138689183988937637950) (lf 7674728338052042227762) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 981891934036115520))) (node (node (node (lf 9740205138888510980100) (lf 1080969471201902608) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124558541550600218) (lf 9298122896727891165262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 972888576092618760) (lf 1827035) (lf 1827035)) (node (lf 3375413) (lf 7969930297422576746566) (lf 3375413) (lf 3375413))) (node (node (lf 1286293) (lf 8855301932278463594524) (lf 1286293) (lf 1286293)) (node (lf 1613893) (lf 122604942491660) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 9002920912068589207564) (lf 7449960527) (lf 7449960527)) (lf 3391835)) (node (node (lf 1319055) (lf 819750794525327406) (lf 1319055) (lf 1319055)) (node (lf 100948774286038799349235726) (lf 891816086688284732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13872528070710259286072) (lf 114354578456614) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 131954482479120)) (node (node (lf 7449468967) (lf 9150666024534118629430) (lf 7449468967) (lf 7449468967)) (node (lf 134154513055892) (lf 846753699786227720) (lf 134154513055892) (lf 134154513055892)) (node (lf 8658067577) (lf 103361341259832) (lf 8658067577) (lf 8658067577)) (lf 1008923977362178134))) (node (node (node (lf 24740957921293) (lf 981902372551442448) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107771) (lf 9298167939321234718810) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 7248510984) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 9002983999846767853648) (lf 3408193) (lf 3408193))) (node (node (lf 14563942549) (lf 9298239962830412316700) (lf 14563942549) (lf 14563942549)) (node (lf 1035945575865442498) (lf 972858889748545556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323242064) (lf 1098959680723795988) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162467)) (node (node (lf 4362346513) (lf 8043645202929371578414) (lf 4362346513) (lf 4362346513)) (node (lf 1712209) (lf 945863680263340100) (lf 1712209) (lf 1712209)) (node (lf 16846315739) (lf 134148203970598) (lf 16846315739) (lf 16846315739)) (lf 963877534184423468)) (node (node (lf 1369155862459154448) (lf 963875879145504832) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 8191327264458147414166) (lf 1098959680723648520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018049) (lf 114355383959608) (lf 17249018049) (lf 17249018049)) (lf 85766739034128)))) (node (node (node (node (lf 1597575) (lf 819750793317302288) (lf 1597575) (lf 1597575)) (node (lf 4094107669) (lf 8855446067257749012544) (lf 4094107669) (lf 4094107669)) (node (lf 1843417) (lf 1098976173398310920) (lf 1843417) (lf 1843417)) (node (lf 3293453) (lf 7969885255928744820796) (lf 3293453) (lf 3293453))) (node (node (lf 13892706439) (lf 9150359765465805717532) (lf 13892706439) (lf 13892706439)) (node (lf 1135012671898730668) (lf 122608700391432) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892551) (lf 765688909715030028) (lf 1892551) (lf 1892551)) (lf 3195211)) (node (node (lf 14698111115) (lf 7600923344060025405484) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 882798991828877354) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250681444) (lf 7674692292762348781588) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)) (node (node (lf 102816082665643) (lf 8855446057362144362542) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 122609103241290) (lf 1728595) (lf 1728595)) (node (lf 139105000128700) (lf 7969930282029413957674) (lf 139105000128700) (lf 139105000128700)) (lf 1080971125167358006))) (node (node (node (lf 1613957) (lf 1116992771199516688) (lf 1613957) (lf 1613957)) (node (lf 1107989974220161174) (lf 1008926169741606984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057693) (lf 972880879511109640) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211559) (lf 891820485607211076) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 9297978754052024352796) (lf 14161191059) (lf 14161191059)) (node (lf 106115624304800) (lf 860285394758287372) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846250187) (lf 846753701934104588) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 846763051944411276) (lf 8855401020266358947884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713357) (lf 107764957872184) (lf 13624713357) (lf 13624713357)) (node (lf 16577880247) (lf 936830092528189460) (lf 16577880247) (lf 16577880247)) (lf 3506559)) (node (node (lf 59926403964941) (lf 1008906378532159542) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443449555) (lf 118760074477656) (lf 16443449555) (lf 16443449555)) (node (lf 2105567) (lf 7969885250431186681906) (lf 2105567) (lf 2105567)) (lf 1135014321366990912))) (node (node (node (lf 5033517067) (lf 117653516124176) (lf 5033517067) (lf 5033517067)) (node (lf 102816351084699) (lf 8855446074954330406990) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 945870276460675080) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359031) (lf 972886378411655238) (lf 3359031) (lf 3359031))) (node (node (lf 5838659603) (lf 981870486714122268) (lf 5838659603) (lf 5838659603)) (node (lf 11953940559313576148996) (lf 105013292875796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194343) (lf 936825695555420172) (lf 16175194343) (lf 16175194343)) (lf 3244381)) (node (node (lf 1269903) (lf 9150404811357684154414) (lf 1269903) (lf 1269903)) (node (lf 131405666967755) (lf 972880879981101116) (lf 131405666967755) (lf 131405666967755)) (node (lf 17249018101) (lf 134148203675686) (lf 17249018101) (lf 17249018101)) (lf 878301993364799516)) (node (node (lf 130854635823246) (lf 8265006138411358617658) (lf 130854635823246) (lf 130854635823246)) (node (lf 48934106587159) (lf 76973061799944) (lf 48934106587159) (lf 48934106587159)) (node (lf 8658034801) (lf 936856480001851448) (lf 8658034801) (lf 8658034801)) (lf 1008926176385433690))) (node (node (node (lf 9887652997286160605188) (lf 1008926169741606928) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362575901) (lf 9298240000213807661152) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 6936642381429482881036) (lf 942187) (lf 942187)) (lf 3547567)) (node (node (lf 14496743572) (lf 7084333445201925619756) (lf 14496743572) (lf 14496743572)) (node (lf 8486466157489704943750) (lf 1098983322371915796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 6936777493816350752788) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 12953329821) (lf 9298023799943902789678) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192783) (lf 107764958199876) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846119099) (lf 846770192461004842) (lf 16846119099) (lf 16846119099)) (lf 878301994572759086)) (node (node (lf 3691405331) (lf 1116998268757803072) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 114354578309128) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 115455969345592) (lf 3162371) (lf 3162371)) (lf 1008892084880637968))))) (node (node (node (node (node (lf 286725) (lf 819749693805658128) (lf 286725) (lf 286725)) (node (lf 102266796662930) (lf 8855365002464456196160) (lf 102266796662930) (lf 102266796662930)) (node (lf 12691900407449987498056) (lf 846770192460890120) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293443) (lf 7248511032) (lf 3293443) (lf 3293443))) (node (node (lf 10537246853) (lf 1135030259721961488) (lf 10537246853) (lf 10537246853)) (node (lf 8389107757) (lf 81370235961352) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 666609716838957068) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 1946378251) (lf 8855220876281263800364) (lf 1946378251) (lf 1946378251)) (node (lf 44535120453641) (lf 107764957872166) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846332147) (lf 891794094777892884) (lf 16846332147) (lf 16846332147)) (lf 3309933)) (node (node (lf 319523) (lf 1080959575597318190) (lf 319523) (lf 319523)) (node (lf 62127843385361) (lf 1004418178912763974) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329366077) (lf 93465736577066) (lf 68727329366077) (lf 68727329366077)) (lf 963877534318641198))) (node (node (node (lf 1089541) (lf 963865983540641808) (lf 1089541) (lf 1089541)) (node (lf 1387172460931514418) (lf 9298276011418640646208) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 104576584825608357357961242) (lf 114354578456584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 7748569363040101335100) (lf 3227925) (lf 3227925))) (node (node (lf 44531361882121) (lf 7600842270470639566876) (lf 44531361882121) (lf 44531361882121)) (node (lf 532543) (lf 118753631862792) (lf 532543) (lf 532543)) (node (lf 2040039) (lf 891789696731381772) (lf 2040039) (lf 2040039)) (lf 3359055)) (node (node (lf 51131384569877) (lf 9150449846254446313516) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698537163) (lf 93465736896554) (lf 14698537163) (lf 14698537163)) (node (lf 138555110105330) (lf 9002857866071852417044) (lf 138555110105330) (lf 138555110105330)) (lf 3187075)) (node (node (lf 102816082649227) (lf 9298276001523035996206) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 114355585384528) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056863) (lf 882803388063350834) (lf 1056863) (lf 1056863)) (lf 963877535123947578))) (node (node (node (lf 13355835527) (lf 1080966172666970128) (lf 13355835527) (lf 13355835527)) (node (lf 8120705081) (lf 1135030259721961544) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846489067548) (lf 936856480001851400) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3244331) (lf 7969939303522319876164) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1004411577950584844) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 7969876222341210996748) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539287)) (node (node (lf 221207) (lf 8855446056262632734764) (lf 221207) (lf 221207)) (node (lf 13960298636) (lf 122610042732600) (lf 13960298636) (lf 13960298636)) (node (lf 2039929) (lf 81371108966420) (lf 2039929) (lf 2039929)) (lf 107214061027344)) (node (node (lf 12684992683) (lf 8265105215404137693238) (lf 12684992683) (lf 12684992683)) (node (lf 16443449541) (lf 14966161500) (lf 16443449541) (lf 16443449541)) (node (lf 2023663) (lf 1098976173398655026) (lf 2023663) (lf 2023663)) (lf 131954482479176))) (node (node (node (lf 13624270987) (lf 138546787188752) (lf 13624270987) (lf 13624270987)) (node (lf 9224227823600260169882) (lf 9298140915524447191126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 972892974139195400) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3359035) (lf 111057922916426) (lf 3359035) (lf 3359035))) (node (node (lf 1761431) (lf 8265069172313467502620) (lf 1761431) (lf 1761431)) (node (lf 47834058006599) (lf 882786897200971796) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 972854492574449676) (lf 16040911055) (lf 16040911055)) (lf 3375457)) (node (node (lf 1564815) (lf 8264979110216524578862) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 1098981670956818492) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615707) (lf 936856480001851430) (lf 8389615707) (lf 8389615707)) (lf 981891931620196380)) (node (node (lf 7583834159) (lf 1080966172667084858) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151126) (lf 891794094777597960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657838145) (lf 972886377069330488) (lf 8657838145) (lf 8657838145)) (lf 1117024662070427760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927836086473162768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376620322962) (lf 8855401031261475225664) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15101272279) (lf 93465736462344) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 7453367414664683094076) (lf 3260681) (lf 3260681))) (node (node (lf 1171471) (lf 6420241642551826022428) (lf 1171471) (lf 1171471)) (node (lf 103916399599773) (lf 122606955347976) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852630117) (lf 882782497342275596) (lf 7852630117) (lf 7852630117)) (lf 3227975)) (node (node (lf 10537361555) (lf 819749695013699628) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 12818677798) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577880243) (lf 972858889278521364) (lf 16577880243) (lf 16577880243)) (lf 3482023)) (node (node (lf 10846928735012479320070) (lf 8265105211006091182126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771728) (lf 122608834936902) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 114852675792886373586534460) (lf 7453331375972059414570) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1135014320159031342))) (node (node (node (lf 1409392645) (lf 1116988373152940048) (lf 1409392645) (lf 1409392645)) (node (lf 93694038668630720082395158) (lf 1080977167783411784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999919527894007962) (lf 7248216072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 9002947960054632546364) (lf 3440925) (lf 3440925))) (node (node (lf 5436088337) (lf 8855220867485170778140) (lf 5436088337) (lf 5436088337)) (node (lf 1581247) (lf 14966161416) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 76971988418572) (lf 7449976939) (lf 7449976939)) (lf 3178833)) (node (node (lf 85837127663781805736280076) (lf 1008900880974020652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698504331) (lf 882803389875388466) (lf 14698504331) (lf 14698504331)) (node (lf 7986798679) (lf 9002893894868871446548) (lf 7986798679) (lf 7986798679)) (lf 3416479)) (node (node (lf 1053937981860438154) (lf 7896071254737473241142) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134419) (lf 115455097012306) (lf 14430134419) (lf 14430134419)) (node (lf 974959) (lf 7674692309255023198258) (lf 974959) (lf 974959)) (lf 107215269199936))) (node (node (node (lf 40133315338245) (lf 963875879145439248) (lf 40133315338245) (lf 40133315338245)) (node (lf 94902964506261946789871642) (lf 8043744299713359953998) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 936857579513495560) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 7674755370644922777670) (lf 3244337) (lf 3244337))) (node (node (lf 1220755) (lf 7896071240443822080028) (lf 1220755) (lf 1220755)) (node (lf 1630403) (lf 972882532268441612) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 891789699281633292) (lf 1957999) (lf 1957999)) (lf 3277145)) (node (node (lf 86441664369572614215221262) (lf 9298239971626505338924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 134155384815672) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710259515448) (lf 1098976173398310950) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 117660831105040)) (node (node (lf 103365704237196) (lf 8855446061760190873654) (lf 103365704237196) (lf 103365704237196)) (node (lf 134154915823812) (lf 134148204101727) (lf 134154915823812) (lf 134154915823812)) (node (lf 1958079) (lf 936852081955274808) (lf 1958079) (lf 1958079)) (lf 1117005970372755534))) (node (node (node (lf 1155085) (lf 1080977167783411728) (lf 1155085) (lf 1155085)) (node (lf 35738222026781) (lf 9150666042126304673878) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 118753430536200) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 9002956978249003581520) (lf 3522875) (lf 3522875))) (node (node (lf 14429642887) (lf 8855446047466539712540) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768159698950) (lf 936830092729516052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 1098955282677858316) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 2214830097) (lf 864786790799114286) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297806) (lf 909834883244310596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599019) (lf 945870276460675110) (lf 16980599019) (lf 16980599019)) (lf 878297596391964716)) (node (node (lf 7583670289) (lf 9298167921729048674362) (lf 7583670289) (lf 7583670289)) (node (lf 119311441649815) (lf 972858889278226440) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050817) (lf 111056849027128) (lf 17249050817) (lf 17249050817)) (lf 783712100156669968)))) (node (node (node (node (lf 1597573) (lf 1080958476085461008) (lf 1597573) (lf 1597573)) (node (lf 4094058517) (lf 8855419045659984740416) (lf 4094058517) (lf 4094058517)) (node (lf 15101272279) (lf 891810587452260360) (lf 15101272279) (lf 15101272279)) (node (lf 3195149) (lf 9002893916859104002108) (lf 3195149) (lf 3195149))) (node (node (lf 11745222795) (lf 8043555121041219354652) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472861) (lf 122608163454984) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 6936741460621285212172) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 12550627475) (lf 7084387488397454164012) (lf 12550627475) (lf 12550627475)) (node (lf 12101460473106039078920) (lf 860285396771553322) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224480056519836713138) (lf 7231970434992514236436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619)) (node (node (lf 90068884532267570048622626) (lf 8855419035764380090414) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 132506252353743) (lf 945866978798223434) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153060609606975676) (lf 7674728333653995716650) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 963877534855512118))) (node (node (node (lf 1155205) (lf 963870381587218448) (lf 1155205) (lf 1155205)) (node (lf 93696104730988573316399126) (lf 1008923970718318664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057755) (lf 909830483788398600) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490079) (lf 1098981670956924988) (lf 3490079) (lf 3490079))) (node (node (lf 5570207763) (lf 819740898920677404) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 666609717040283660) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 7305757406889440149516) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 720662262378037388) (lf 8265069181109560524844) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 105015306715186) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 909808494763917332) (lf 16712130775) (lf 16712130775)) (lf 3383707)) (node (node (lf 4094009387) (lf 9150449851752004452406) (lf 4094009387) (lf 4094009387)) (node (lf 133605092909203) (lf 118760074346584) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105595) (lf 7969876243231931924530) (lf 2105595) (lf 2105595)) (lf 1008913531800387648))) (node (node (node (lf 1188989884648439812) (lf 1116998268757737488) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916399648939) (lf 8265123242996786741326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 111056849027080) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 936857580318883910) (lf 3391797) (lf 3391797))) (node (node (lf 1220741) (lf 9150449837458353291292) (lf 1220741) (lf 1220741)) (node (lf 55530236715013) (lf 76973062479884) (lf 55530236715013) (lf 55530236715013)) (node (lf 7449927759) (lf 7748569336651822268428) (lf 7449927759) (lf 7449927759)) (lf 3490139)) (node (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 1004411581171810364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710125068344) (lf 118753161838630) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 136352529055760)) (node (node (lf 104465350082702) (lf 864793387868880954) (lf 104465350082702) (lf 104465350082702)) (node (lf 134154915709076) (lf 936825693675814920) (lf 134154915709076) (lf 134154915709076)) (node (lf 8658067569) (lf 1098981670956531768) (lf 8658067569) (lf 8658067569)) (lf 1080981571400237142))) (node (node (node (lf 9887652990688889487364) (lf 1008923970718318608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064438813) (lf 9298239996915272777818) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 134148203970568) (lf 876645) (lf 876645)) (node (lf 3440961) (lf 114356457799760) (lf 3440961) (lf 3440961))) (node (node (lf 10738647188) (lf 9298275991627431346204) (lf 10738647188) (lf 10738647188)) (node (lf 963883583311200390) (lf 81370236551188) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194321) (lf 765693304271880212) (lf 16175194321) (lf 16175194321)) (lf 3195235)) (node (node (lf 6509830161) (lf 8265006131814288850990) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412361) (lf 972885278027612228) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315707) (lf 134148204101670) (lf 16846315707) (lf 16846315707)) (lf 1008913530458210348)) (node (node (lf 1369155863667114000) (lf 981890277923422272) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 9076798002144061571222) (lf 3758407688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952545) (lf 114356457701432) (lf 17248952545) (lf 17248952545)) (lf 927827290380009488)))) (node (node (node (node (lf 1204363) (lf 837765192095219728) (lf 1204363) (lf 1204363)) (node (lf 7852236857) (lf 9150593972437638709312) (lf 7852236857) (lf 7852236857)) (node (lf 2040025) (lf 103358120001544) (lf 2040025) (lf 2040025)) (node (lf 3326221) (lf 891816086486958140) (lf 3326221) (lf 3326221))) (node (node (lf 13892968591) (lf 9297933718055750565916) (lf 13892968591) (lf 13892968591)) (node (lf 1135012671898730652) (lf 111057050353672) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 14698373275) (lf 7896071249239915102252) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 1004411579963850794) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028083) (lf 7748479269057321205780) (lf 139104933028083) (lf 139104933028083)) (lf 3449251)) (node (node (lf 96218878664843) (lf 9150593962542034059310) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 111057922941002) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754468896956) (lf 936842187156095018) (lf 140754468896956) (lf 140754468896956)) (lf 1116999922186387510))) (node (node (node (lf 1105927) (lf 1135007169977434128) (lf 1105927) (lf 1105927)) (node (lf 135252682399894) (lf 1080983764853276744) (lf 135252682399894) (lf 135252682399894)) (node (lf 1567320846489067610) (lf 103360267517960) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3227943) (lf 7969903274725300846660) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151776) (lf 105012756152332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 846753703007846412) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 846764701413179532) (lf 9150548925446248644652) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14027366541) (lf 122608700391480) (lf 14027366541) (lf 14027366541)) (node (lf 16577781975) (lf 936830093601931284) (lf 16577781975) (lf 16577781975)) (lf 3539327)) (node (node (lf 4094009357) (lf 1080963973643829302) (lf 4094009357) (lf 4094009357)) (node (lf 14564352149) (lf 118754504335448) (lf 14564352149) (lf 14564352149)) (node (lf 2105535) (lf 9002920932959310135346) (lf 2105535) (lf 2105535)) (lf 113262784528456))) (node (node (node (lf 9597722763) (lf 119852807815184) (lf 9597722763) (lf 9597722763)) (node (lf 7010609527555859234970) (lf 9150593980134220103758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537232) (lf 972891874627551240) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3408183) (lf 9002983994349209714758) (lf 3408183) (lf 3408183))) (node (node (lf 5838921751) (lf 1008892084880998428) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 860285395295158292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194319) (lf 9002947933666353479692) (lf 16175194319) (lf 16175194319)) (lf 3277149)) (node (node (lf 1564827) (lf 9297978763947629002798) (lf 1564827) (lf 1564827)) (node (lf 114912858300559) (lf 105015977672764) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114393) (lf 882808885621522470) (lf 16712114393) (lf 16712114393)) (lf 878304192388087836)) (node (node (lf 4362461229) (lf 8855301948771138011194) (lf 4362461229) (lf 4362461229)) (node (lf 65426781003847) (lf 1098955282677071880) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658034785) (lf 972885277557686328) (lf 8658034785) (lf 8658034785)) (lf 1135026965952036954))) (node (node (node (lf 95118293049483) (lf 1117012562409111568) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389140541) (lf 9298276029010826690656) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 7305577262904345001996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 14496825494) (lf 783720897994670124) (lf 14496825494) (lf 14496825494)) (node (lf 44535120453701) (lf 1098959680724262932) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852679251) (lf 7674647256766074994708) (lf 7852679251) (lf 7852679251)) (lf 3178861)) (node (node (lf 15100813469) (lf 927837185985019950) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 107759388057668) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072701) (lf 882798990016839722) (lf 2072701) (lf 2072701)) (lf 878304193596047406)) (node (node (lf 102816619585683) (lf 1135012667535720512) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348809) (lf 118753161691144) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 1098993765584617528) (lf 3187075) (lf 3187075)) (lf 1080949679992307728))))))
set_option maxRecDepth 524288 in
private def p24480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5e38f86968e271cbc39646d58e5e1b52334c72f0cd1195e39786568df31cdc37c46078e6e181a369c7370da51afe39b86be8d4f1cdc35346678e6e199a32ec7370cb91c2e38587128dbf1c2c36f46cf8e161b3a36ec7170db91ace38b86b28d3f1c5c34f464f8e2e193a30cc7170c311b2e39486ca8d631ca4358464d8e52193231cc7270c7117f639385fc8d6b1c9c35a45b58e7e16d239ac7390b691bf639e85b48df71cec2da46f98e6a16d223fc6fb08fd1bde37c847e8deb1bdc23f46398dea11fa31bc6fd08fd053e31b814e8c6b18e40a746078c6a053a007c607001d1806300800e8bfb17f4007462d82e6112c23286e90e5e18b4084812d0e5a15a42c686e70e6e199c10d82529eb70cdc1ad834a849f0aa412742538552094a12ac2a904a9109e226842687cb113c1f243e7889e0f9a1f4c44f07d10d56228835486b311441ac431f85920c7a191c2c906450c76164831c874f0b2c1d344638896118a22fc44b08bd118622584609e9b05e47a64eab88aa3aaa160c18505813cd62e18f349e33115c78c4f0582ee3c12789c4b71e253c0628a8f009d7f0b1475f4ee385523b8a176c2c705d93ba622a8ee89d5b0ad475641d9856a07621b9c45906e510b622a842c866f0b4419b436d88b20db21b5c45906d50dc622c837084770acc11d423f856608fa133c2b104cd0986158826084bf0ac412f43b985a60ee217dc2cf05f50fee22b83fa87f3115c1fc43f788ae0fda11cc2b3047108f6159823c9d27025c74942fd859e0bf217cc2cf05f10bd616782f485ef0b3c17b43f388ae0fca1fac45707e90af615782bc9d2f137c74b443588aa10d2218c455086110be22a842e88671154219446d88a611b2235c45308d511c62298470852f05f414b4ebb88ae3aea7acc03305bd3d5e24185268d8b1bc436246618e3e19827aac6870e293d4e0c082be9ea3026c04b802485bf0b1416f4f4f856614e4072823c9e9b112c2f384629d07046c7414f4b821204b27a4c1730de604b4319c67d0c65119e22584669e8f137426d848c9e8b0acc07282389e8715347a0c6eb0e3b1c7c38e4f3f9e7e3d04093812917a13d065f8812317b53cfe5f18bd5024a30fa79ec5b90b82165279dc2d109821232131c2b104c53ce60a8815b01ed192e338864a9e6f3cc40bd815b02713cd62dd859a9e6706741304f3182f603da797c1e912f53b7e2f58ede8c231b943084f2d81ca08fa795c2cf093a0be2132c2b104c93ca6158857304c93c9e089813a997f175428d858c83bb0ad40ee4c9d855e05f415e4c979e3e066a0dbc1b7192e06ec65f41b7838206dc64e4d95837e3652792c1d91e4713a4272848c881b0f64206419b831201640cd42c18bf60b021aec33706ba0d2a790c98913fa07944324f1f9d42185278ec0a9015a2f4a78dc5d70b193c6607383f69e2f00c47874f1582a2056c07c4f13831201740cd4f11839a3c2a787c49105c11a1e37286869e1b05440ad80fe9e1700dc0c646298ce218a2784c5fb030a0afa14bc2970bde0afa783c5db05753c1622585e30712119216ec2c509220b72768c0591da11aee24786ba9e073bc42f485d0820317ec080447380ba0662080c453030a11ca07ec0fd02a60402780c0c5077108ce155823280a700b416e80531dff182c3404efd805a00a46624efb805a0b72101c02501d2080c11e4ef9889611940958ef78dd23bd6397862c9de7039c07f4ef18ade15b42464eef855e17d41604eed855e0b02775c5710b350dbe22c809f06dd3ba62ba83b108613b9e33c86ef8de21bba772c0e5030203fa771c56b021a094a770c2b10af63b7e26d85d088df114c2374edd830a0b0209fc515018a082a09ec13d02a204fa176c497008a0bb2305c7290c153b6e27084fa9db3010c02b4ed78ae6174276ac5eb0b293b4e2c284ca9da300a405380769d9f17fc33f4ecd898e11fc37f87270de93b2e25984c69d9318ec37f4ec785ba132c762c6830e071c5c3814ec383a6360a34dc69b0e4e19fa760c0a518553afe249803305c13af6289857d04193aee2a180f107ed3ae60b9814f08c618d439b86e69d6f1a6c39386149d6b15642ae85d09d670e54758c4df09f53abe0aa815303ba171c11f4ead89c20772755c57108613aa6031808c9d4f114c23944cd8956156c2b085d08993133423b84c89d4b12cc2654ea3891a13b428385d0800f06ec003436f89d60dba0edc2b503b5167e22c84eb06e516762ce85b70b3d1a8e22c836e8d271b9434946438d46190a345c7270d3517fe2ff868a9d431c9c3214007800e000c25a81988d77161c265468d81ce05aa302c6050d75180e301868c9d3f1a7c38b86b88c13182432446a38e4e1bfa31ec7290c79075e15a81d68c1318243514e9d8c7a1ca4322463b8e4e18ea323c7170c8d188638786209d3703ac077802481d303b407480249d33038c0708024857f0abc15f4e9788aa0e54193836e9d2b02ec1054e938b7e16ec0cf81da9b2b070c0dc8d949d2332bc0528c2c9d1f02ec746c50b04153a2e0a9815b02753a267448e8b1b5608646fc4e8b843e08446e24e899b5e373c10a8e2e9d0f05540ae813a9d0716fc2db81a304c91e2e3c587b90e9207a43c1478b9d061e2c0f287549d0b079c0f8881e9d07079c0f887469d03079c0f8882e9cff039407e42db858a0b6a73ec1790575) (q (ReplayFast.packedGroup 6 0x29403b413b960a00e40c681b505660ac480c8b03055e04ec55c81c91602092c25a8197117a2c2c2c589e303ce132245ec5c50b7e166a09dcb0505660ac480c8b03161601bc2e282b10b7e055c0af82b30252162c09d859b117a07ec4645077961e187c34483cd0e3e2c1a83ac30f05bd018e03181aaa0e70f342b15071893a0bea837c50301720e92836c2b1055e132c03d857f02420a7a835c41f0ac541a613f8726a0cf0aa42b486f8a0cb09d413f89d6a0c709c406f853103f6090411987270cba19ca7e0cfc120c628b41c08860a0c70e241be885a9f83218c517837f14850ede24182f9076e0fea289c5131f8141864d989ab070a20ca118c52d03f6090c118505f8b720fe282ec52b08061532808c15b08693f1604a8fc48d87039c07c46ab886e159c2ec81731f660a24808406780ce017c1a2435782ee024c1ab84668b4b024c36186bf0d561b9c1ac85a52089416e0c082bca0b3010401680571dfe0b6a82bc11f0afa10c282ac5e90a4a158a809c5d92025414e2f98562a0a304242b48252a09f0a447944fed830a3fb2826c2910b35412e2ec843708c941262f9846ea08f179c822c177070a119a821c43d025d410633487348b1f3b742c7502d94820e0c53b4f5d82e6042c21c8f5d08c5251608482790ad240b244bc897128a10e444f4897886e10f444b503f81e20fea81ec52b0aa140ee158811302d540e60898264a06f16dc27d503581aa03e2819c4eb013e0dc27aac49305be3d5428e406d813201b2802c0df200940c61c48a44a05f19a433a502d8cce09527bcc56b1ef140ae815887106ee2192815c38506fe28c2814c24110793f3e0898fce8cc7037c298814f0cc608ca813c0cf01ae0092812c3ab07ed408e8118119040d3e4e2758f92a04704fc81182089fdf3fbc09650238a2610c21abc35720431aac376501f851e3c9a087c10f01a204da80ec1fb1dc5406e0fd8252a03302ec103501781e20fe280ac0e707f1404e23190119dba1632807c09301222632806cf5103b90cbe19783ab0b8210c2805c2d305a210ba804c08b200f035409e4f93813e0772763c1e9121103860ad80e301c23d947c98ec6a00b14c4119432f875610bc1fb832f1d35400e197811d0865400607f80fd01ae3a627fdc3271ff53e6e7cd86a89fff037c2988ed09ffb104c1fc4ffb8b6e16ec7fcc4331fef05743514ff59dda3fce2dc85bb1fcd3fc6319812e9fdf18c43364fed8bf611c2316c43d0c593fae338866c9fd305742194fe583b2075c2e38fe49fcf07747f2c161047d3f8e1d58eba9f5b0a2c7d64fe1833a3c3e04f8f0e9fbf01dc7eec61f0d1104160078648819303240824fdb8af606941324fc385623f0a1eec6710216159c0a783dd084d3f6607280fa9faf1b0437546d58daa1ba276dc5eb1db53f562fc8f529fa7170c3994fd182aa0afa7e7c19d1e513e9e08482791f4d3f362dc85c10b353f2e2658fc98c3e1c227e3c53b0ba13f1626c83569f8715dc1318fc18a1e17427dfc5f9057d3ef601c818c9f7719e437784669f53044c7d44fb98af609927dbc3ab086217041fb4fb5833a1ccc0ae8f289f6710f47d8c5d908c93ebe2f78f529f5b3d4c7d5c19d0b6e16ec132815d0e653ea60ce87330b8609927d3c56904a91a3622b868c9ee317dc7b84fa58e2619d27d1c3171f431a643764f9f81a603340124f9d8bd63aca74bce97064e027404c842f076600927cdc6c107d13e6620b8ef29f2f04547b24f9587563c627c9c08701b204da7c8c1d703ba13940d84f8f82c203da7c6c3991db53e2e0c1846e9f1303a411f4f87812a0d627c2c5f91da53e0e2be8434820b04140964f8187fe3dfe1738f7d8a62037c1f44f2d89a23cb27bdc577022e08141334733833a076a319c6330e653de608684289eef05540b080f89eeb06bc1334f73830611c27b8c17f08e13dbe24e836a9edb13441ab4f6b821610ec7b4c56708513d7e0b98f5e9ecf022c7b2c17b01aa04da036c32b00d93d8e193836e9ec30c9c08f857d08653d7e7828f5d9dee04ba799cee708c93cb604983569e4b134417383589e1f13ac0ed4f07830610742374efb8c0a1a1277cc28b04193b7e0b080fe9dbb1c4c37442c1855e0b0231bc00f0c6d3b4e0c08eec9da3053c37e4ec78102009275cc5d9087a118a757c4e103b139f6062851504190d76168835c84070acc101473f88963ae239ec2c51d8d1cee1598f2c8e730ad4792473782e63be2029c2c500a51cbe2478ed28e5b15bc76f4729856a3cca393c2a71e0d1c7e1628f0e8e2f0b1477d4473896e11ca387c1bd1da11bc60ab8eae8dcb17dc76e41978312065a0ccc18903310c96164832488cb112c23242e9858e0ba211ac2ab0469064e0c381928323061c0c8418f830e063a190c2c9064108de155823684630aac118422f855608ba128c2a904a11b5e1538e7c85770a9c15d467d80660b6a16cc2c505b10b8616282e0874b0b2c1d242eb858e0baa177c2c705dd0e8616583a087530b2c1d443a385960e8a214c44d08510d5e22883568c6b19f431a467b8cfa19ea337c67d0cdd199633e8664829f1bc40a746318de218c2356c6f10d5919c637886d68ca719c4329461f8ce2187a309c6710c25003e372800e8dc31b94370461d8dca1872386c70f0e191aae38786aa8d331c3c34c46598e3e1962360c71f0d81) (ReplayFast.packedGroup 6 0x45fe1218832a2fb268c0f08888a11f32cc0e18e0a83db423c0f681ef03c620828bdc9a503c2222a8b6d16d03da07bc4255179875e00928bbc11f04cd45d60208052a2e70aec8548554a2e316ec76950c78a36431c23343ef80920fbc17d516f84b208328b6c86303d627ea847d08f10aa077c416515d8baa146c2a84915a2ba24541208926a2d71ab439151698c2219228b3cec50e3d1a4e320869305d94596016873ca2c705e47dd5115a22a20328b0cf1f20f1457e2aa86990e41457612182471219456e0bc9144a2b305cc8a2515785ce0fa28aac179080a3eea773cf4d1dce1b5a7ddc5e71f761b5a8a9c91b03ce23fa8a8cc2f014a32c28a7c2470a36382a8a6c92703e220628a5c247103145268a481e903ce202a8a4c8fd228f07c44025145880a43968728466a1af14b42aa407d8dd614b486b407980fa000c03c514386fe24e27a0cf4108cd45060f8881aa05b40b42aa490783ca241a89fc51b048e375a89ec0bf0415412620d9048a2773c8c0ee4663889e198a81bc5c3206d0d7625c835c8407122c101473d89221cf2878c48f21e118e62488638a17b00a485e45a586f616921abc37f06ad410e0b9904281c3054c070462d84ea18b2888c1732221440e21c91029daf0ac476b513980620b8289bc4911d49053e156814e9f530a3c7d44f2586f23c9289ac1bd226903b6076823ea07f150c81f505184f241427e7c2911f9d3ece0b98fb29f33060c7cc4f17858a3c5a239c18908e51b9615786e48daf179c36b510b8726442a89ac059096a066283ac49320e944ce7c881aaa02f150c80b51318932126c2e8512f8a5a08ca896c3ab2255449e8938a3d10be0dfc5154fc190de3f02895c115086144a60bf846ca24f449c1c2837b14ad449e43e837710d540d60bd9034a24b171c2e185171e8d448e24284aaa243448418683071c75448662882ff1891447e0ad8153026d0ede00d80eb076d21be437911f06f60e1c52e511f90de21b41bc888290df0e141c1837710dd447624f82f8a237011c0b55119940a0dec4fc49c5938a0dec4de435581260dfc1aa5117a22e02b40548bd8a22f317c0528cd8a22b07bc0f8891aa227144c106503fa07e03c41de83f8a22310e423150fb880243ea887c6dd0d7108a60fd8228a21b138c246510b864e3fec238815102aa10cc2e186a2a213024c1c084d106b117ee0c285fb08dd441e2dd85c30b2944162fa8ed2a207042c87f510182e604b287fc173025d43f60f681f1102943ee2ef903c969b02dc5a64f5d8bbe3d7287cc57f0a8e149a860c4252182424a87bc00b019543d609280ca8003000416f504f833a413a879c02b1db129de53b88f4a1e3161428e4639858a12d40c486390cfe3c5a877c2c5212a3b1478b4a7794ee10e453e50ed93be07a44b04fdd85c23f7403d50eb9fba0b7a874c50b21cf02ec106502d8e3a1bea544d02d14e91c4625a8a890e2143967a08554a1c706f483650e18d361c7a86fc4b3084a0c7286ec483041542560de9094a1b7121c1dc50d9839e3ef2768c06b09820cda1efc50b04190d4e1f083df06a60d4476850d78e3a155222ac45708aa3c0286ac2570535434e11f820894cf10e453350d188121b2c34050cf8c321832820c56b20824072866c14308cd3e960bc85e70ace10dc13f90691f4a1632780c2d31e01432e2be811f04c94326259909f8922427a7b8c3991ee1431e7a085509daf17ac76b50c5808a0642861c66904a5430623e83a6a17f15c421650bd814e01f285dc05b00ed0c8602d84b30641066e25a81bd033518f631e8600a173150c81f50b78346046c12f464f832207d4327863e957f08b455f50b58bc20aec8548550a1670ff481250b19636074c09d50af8396018a5a5c22d169542b605c8503074d42ae25a84caa15319ec39250a78e161c1284ec68905c12d3621283a695b3427438384ca956b425c84d8ab515fa2b647888b65043a2d3255ad097214e088455a8f11043e2b8a853d09715c22afc7888223167542960e48062a14712d426350a18242032a84fc2e11d8a131a84ec6871d7d426e15882b3157142660208050a12f0ac41599018a12b12d4397509380b61094191509188420e6a540ca81005a00a45604a81953200c4540508f83c207ac4bc508d8c921874836508b83d207c44b7508983d2131a843c16302ae03fa842c16302ae0f2c07f50838abe12aa588c05900b62c6c5888b6ca103121c293507f80862c3e58782dea0f3016403b50778d0e1c5a588c2b1056a06ce260806b03652c3e344861300ad2c2e25b8320960f1814348414f88a202540a74b0580ba12dc1914b0380b601ea56ec68705c12a2638184ca80c70ac415a8062827704ec0b18157151200b40158b0715ba0f2407f413b82762c060b1815701ed2ae6285820882772c3c09d8b1105660ac480c8b03160a04ec588848f16160acc158901916060abc14f829b0afe06d483b81cd16022ae425a805909961c1c30e8077014a2a22585c13b05660ac480c8b030b8a16fc1578b0b20f241f62ca829c96172c3c15982b120322c0c09d9077160206d40908b11096a41e47888ab916160164397907b9f9201ea83ccb05162141de58881c7160b0864582506d80b201ea09dcb0f20ee00e40c681b5079a2c1c248871f0cfe1a0c750870302763c440e38ab91602016425a906c832f))) (q (ReplayFast.packedGroup 6 0xa9c0f581df23da178440e8747104a209c296848d08a2100c06f8f2507ce1b1c35f86fb0cca1c64119903d03f2146489291af1062159c1d88828a38313848f284df099e4704410895312e225cc1bd809323b9470627091e50306137c2dd84cf03c22134419884f012a100c7cd837508e1168e27085bb1da605242e38d950e7616ec7698149238213842d151c189c216ec769814903c2077c8e0883323eb137c42684cf109610149018901109d476648089928b47168c8f691d18486254a2d1c4e123ea137c26791d1120210142d181eb23460ddc41245a3904225c44a985a323b225da2d1c5a312e51d1e3c181eb0e8d47d641581eb23bd47b60f582451039476e2029114a3770b4c16683ce8eff1dfc7a34ea98a32154a6cacd95105e07ac4bd4d9583c2077c42b493b8ace10ec08591da924f047c774473f8872042c39f49078032026c7c84745806e3aa20dbcd95036d15468d7855083db42a436b41498e8a12a43a281ed02924414483491d86ee0b9c48e84668e8b05243a2892723fe1d162dd8f071a62137426f89010b8e136c49d91f7029246ec8f0891f0e761d1248ed0211f0d204612391448e8b052440884df099e1d1448e491f870a472a480c5c70aae104c8f68f468e8b1d143bc91f49023247c40881e51201480e04a83771f3524ee90184051276155c3bb5203925e1dcc200848d0aae24b2900c405126147fe0f68f85129947f61cc8ea6a3f3060c2dd841708dd247648e880b06f647e28fdc17104fa0aea8fcc8fd123a247c8e2890ca3c3478448d51f79f0a34c28fac8f903ca201a8f8c17706fe119a8f1c5190b2d1dbe241848709d91d1626e84db02921d147a381e50edd46f68de881aa3b704b4319c633197d47262919106a35f14648834927a3c6249a8cec3ad07ed44562ea9114a31b46242315171a2e21baa8c4c6eb202645c638e85a90a99454e0ad8eaaa29b07ec37586e70cc2199c11881d3049d44560b98feea21b0ec4193842c9fdf0a2421e851b2392118a791d05104f204247f74d31893212aa0f6c4ef029216ec76981ec9a5b139c886477982f234b20a4c4eb09c205243bc8f230b76171c769873b124a244c2ab893d1a62253488a8f07128d445640b8175235e34b2698c5bb0b8e14848354d2d8bce0914200846707ce1baa2abc4130aad06161bd8f9a829347d40a4841b030a139427485c723e214848294bef9a5a34c41818beea1fb0a244494185830a3bba792c0df22ad0f9e38e83e70a3240f20a4d171029243f2407c2412339052688a917109ca13a42dd85c723e205241fe8405229a14842b1414989d213948b891f109d6138488a839b03a2454c2dd85c723b607c40bc91a10dd61b9c36086670d4e46240a4880f08323c64284856282934634078823b1fca0bd440881f90a1608040ca82e71e4a39644048de50292087c127518983a245c48a991db02f24684375871d0bc6171c8a691e90e7646228edd17109d646342f191150b8e202c82286e70d4e44248ed91f589d213842555115a2e244528f9c48d01ce0b4c16783faa3e31d140f88771091947be1fb83f301de0be28f6c2d3059e0fca7fac26b22c5145616985150919203e40788071f022042378c6f11fe947ae3bd848c8eef1ddc24651e9848a435a1f3c53101be170c2e386c10cc20f9a49fc93b12920ffc49f493b880a100c49d51e786f6168e0498f9a87cf0f9c802839d03f2145a2abc3ad1e31154e2ab85a30aa51d163a2848ca3cb47940ef91d0a3cb25bc0f0884aa3c720640f28908a3c323fc0f2880ca37746ec40a51dfa38207844bb51dd88063e6a8edc2e505ce247c073841907f147664b8837712dd475e08a8136a307039c8c151cd8a36177c8e651d582e61fca8e8c96f03d6208a32ac1fb0a5a089c8ea8655028e47428eac2270caa195c333871b04a616842a751d38a5a435c0fd91450e32050c8e8c65d225d473e2099024a2b314b42ef9158a39b472422f51cb901e0ddc40651c98dd61ba438e87130aa2471e2d48cbe9def3bdc23051c5812a3e6e06f8f9aa387159c085858d0c6604b27cdc2e70a623e6a8cbc27f232d470642991bf83be20aa8dec90b03ca24a28ddc9232373079448251b784ae06b28dac44d208146ce2ef8466845f197411740a1803e006c050422f8cce08bc0e98250a3630a24098458f8bbe146c21e8fb30512163a820c2ab20813d267a4846486fb0e241be51afa286205a1bec37d101d3bde77b90fea35b078c0f7882ea357078c0f7881ca34f469c0f791a983d224128d3c82b03c620528d2c69321890c6e18d8636a29305442184f9b9f360d62773c43d05063b9a0f6c1ed2291454e8a98905125e13ac1bc8936a2a70e0c1be915309d624aa8d1c27b22c53cce2f38f330dad46862f18466a33f10f471a519d84fa458a0a6c14d06b1466e0f69149120f205c4838924a33310148cbc37722c542760288613213938262c585871c1146560e990c51d3a11ca8c9c49705dd4646795803f00a135c60e98d7081e303c411f518f87062052667c303199d463648e81f1101d431624b90c4a31704fc1ea50fda1fa248a8c4c90d03e2201a8b7c0c122dd1c9e0b882830e4d3ff60738ffc9c7b462471e83091c914626181830f1cb9461e882889ca30b16a42a7518385ca0fe2098c43d1f663bdc09851818e32153a316c5d90c59) (q (ReplayFast.packedGroup 6 0x32a40528c26931b0a2442c487190e226340f28a08a2334464446526783f61cd4334905080fb177c03e91f0a2b70e148ad4193808a064a4bfc38506fe25fa932c801111a40ac7d95263937207944af526183ca493c4cb912d141d466613f9198a4bf079c3f950c39d0a210232fd0c30cbd46c60fc810304c526d64da91b0830b27fc509840303094976139827511b1496e13f827513c149663a9878903ca1eda911c5e12445495e4d981e512b14906920888492770a2449d524f8a3617540ba824720d242a481e524d882e03ea8e3d1c722b9492692581e5134948fe12189b891a310dc46851af82f2119a845d08b10b1466613a89de936b26d40f8923e9fdf177c9298fef249545fe0f2916304d625aa7fac8571fea21228acd24d0ead44664d381e5144d12662dd8ed3093143962ef852b080243927cac3fd08023e5450741e783ce1fba830c41d01fd21ce61883031bc512662e3873b0931213642b884b10422134429884f012a0ddc2ef91ae893316ec24c83fd240e060c75384f71a6112662dd911920c2126426784ab09be21cc8ac8247048626ac4d689b312a6177c0bb891d120226ba459c1e5114f09044ae487389be45644398ea909be133c48090d690e7077c0ba81e5114e22cc13e808b10e5229e0ba81e5114e495413f9163246625628acc4df099e240492449b5a33226d2830c5bb20c244660c18d3109ee11c2830d02920c234c2814d02922fe215a814c2472051418626f81df249e4184419882123ea214a830c1df01161fda754d11920c202bc75447f789be456413487f6914f02bc45390611d524462453c1e50116229a927c08b249d06164dc897d14160614509516ba2d61532439c8a1115a21cc452525592be26844c588738a5a0914740483f90ce221c41f887306ee14b41228ee68b031be42c0854ca4a72354928c1e91145492e51281e912f948ce296824522e5464e0229192a36320cc919883aa33307a44a9515b86fe28ca740c1771d01435e8d881770bbe3aa44d589ad12a624744d74ee78bc2456a754c52d0bbe3a0486b89f30e461bbc8f84e818bbe0e148a248b3a2e63aa42968958914f3a0445288ad114e22cc8cc4e81a45e14b44ac8ee712bd1fde92787f71d5220e474087fca46b09fc13e8802a2b3137c9279235109620cc42688530fe60ddc8ac523589be170c2dd859b0fef48d492592510fea1ff48cc87f6a4a305c477391730a5a20e2925c87324a2221a91ad235249609fc928c867107e200c1bb880ea49f215c400883d110a40ac407524d8f7607943c6524b8fee0a0c4394185812a0612924d00f249207947cd8a0906f627f2924d00f12ba26244c68185132548ee2f0921b215248ea923c78503ca1eba91fc1e512b548ce0f3881ca4630bcc025508b9062079c4454e5f8606397a4c3d08b130d48be0b892329d0305c42969232943b212c740886290f3283c413c879104d220e50e8882941f48bc0f481e5141d287650e81f1247d48be4b981f11321220e918888290f3213c0f38878a40f3cbc9179245240e491c4fc81e51309491e9038403248e07944808a0ca48f24044c75207a40e079448091f8a40f24049035245a48a2184201890110ed4916200840512022172917cf2f245e49048ecd1d9248727f40f28988a483267c0f28a1ea3b30ffc8ec81e512022842917c5c710ca22143ab83ff1e8e155c43d4f2f94463cbc9178a1d080a261a50eca1d03ca2672917c1f103d225dc202896e9e5f3cbc441840510c53cbe918840510963a060f38822944748bc7408a2303ca268a740ce811e5d48be9178888a47f07a44bb523d82f2475291dc55521ae20de2958836a4730ddc4395237a232214a91ad23503ca22ca91ac27d0ff948ce13e9172a46320ac0f38852a45f3a0442b52178b8e080c11e92171e8d324664880a5181a074c5ff4c919922074c64d522d930a07944304987930e07944fd522b910a223421e8800a45337e468582231b9d489e30e8076a44b07ec79152238baa2882327c0450c9d488613989d6a43f170c2dd82990b3548762f282baa437178415d521991a6277413c8a20a42f008c10652158bbe178450e51738bc245ca8bac02d2191448624891749cab010c0208d6c875f0ebc1fb4e418a5626ba71ece3d18e1317e8908c5f1c820c0c72a5213893e0bd2908c019002203a4025520f842e36b2906cdd71a06086c6d2520b91b210e450d420381da080a902c7bb0a361ef2464c26b04fa09fc46446518c2219428ffd20523fe482c20087c0a40b48143f1520b880a47fa4e0c247138148262f085e51491481e2028401130148163ec83ff0f9147fe3ea84030f8947e6202840113e904c60b98130a3ef14b44e34ea98dae19dc883871d1d5147b62488052a27f09fc89f51b192ee283450280952361477613e826b118923d647a81e711653e6e4fe8a1114123e6c4db48b384fa09fc45948f584fa09fc47a51c184ce0a7a8d8c9f9140a3e6c4d9435d8b86441c1de83c708620d741a451af8a563c92892c7af04fa1d8a866c50b0a4d3c9617383590d521a9c36086e7219a455a412c9ab029a26b212cc0c104b2081a3a3c04705f1053629582e7029a0fa235fc1fb2009168e0b991b08aa3177c32e87190aa1077e69885bb1da605242e384e10b46365439d91f909c216ec76991e509b6137426f84cf2382) (ReplayFast.packedGroup 6 0xa0c463418591ee09bc4f8414f8d52043e38e905c80fb16ec783810f03be16ec2e185c7029e01f4072823b045e062c90b801f07be1652086c659045101f62dd8ed300fa043c24c814e80fb04340c2822f029e043c26f85bb1da60aa4936810f045e0614086814f0552137426d85bb1da6171c03e8243049a08044d7424d821e0aa42dd8ed312a6137c4d685df02ee133c200891d135501f6087822f030a04340a782a909ba136c2dd8ed30b8e08048fc85df02ee137c26784670dd61b9c36086a706b20ab4048807d104a26ba03ec5df02ee119c37586e70896137c03e80df049a181a03ec07d1401093633084cf0a5a44bc37c824d0f460aec4ed43598f0625cc4a982bb87ce3d1a154c17709be0794123897f09ba136c2e38201055210043c382ba8553177c7dd846704d61bac4b2895107ce1dfa086c185045e053c08784df0b763b4c0ef9241205621c4807844b02ee0d644f089b7055204344268a1101be18d43638f8113f90436084810d11ae286414c8eea86b3133c2e381e5116625ac4ae917f03f609ac1fe86d70cee19e433086ad200a0d648c18992830b053c08785bb1da6061424cd259057747247a341858576043c0c285bb1da620cc8fa8820830b0aec2dd8ed32052053c087818503bd0aee2dd8ed3205208bc08784df099e171c9208871105e215c424883d205602542f3817903f609ac7fa82bb07fa19dc33c86610d5a40141ac918310f508be2dd904d029d061690f87f6829f171c39d84990b763b4c0a7810f030a490492b82430aa1061608784dd09b6171c0c282018aae47ca0c2c201029e043c26f85bb1da60614117926d02ee16ec769865f135e14b412191f90ccb177c863465f8a3605dc2ef84df0b763b4c267840111ea119c12186eb0dce1b043538824845f053c1008247021e061413f8778830b137c2dd8ed3099e061426f915b03ca19943c78f46840308bc2dd8ed3021e456426e84db0b8e0802117c14f021e137c80785bb1da64464920902b099e08bc8ec8f9a845f0794459827f1326458c1ff8988829f171c39d814f0b763b4c267822f107e216442988411066175422582750cbd20fe2dd8ed3029e08bc08784df099e178441f886d110e20e4422845104fe197a41fc10f02f224042dd8ed3029e20fc117d02924824464417885724b6212441e86d70ad207ec33986671f4e08ba0a7c5c70e76053c426c901021d1fde92287f68403155c246414f8b763b4c100810f09be133c0a78853109e1004426414f8402077c4ab814f051e1ff40b8883e829f255c43b883901be16ec769810f09be0804443851b105621b481484990b86053c0b681711e4e1ff20a7c27f20d219dc33c8659029e46c41134957840205e441fc5bb1da6043c26f9029240e20fc13f923a8403043c26f81df093216ec76985c722b2255c814823b04023d1a4abc857223209fc92086d70cf21bbc932817b203d23d62ef84011e8243ea3bcc4df0b763b4c26792070ef23aa486b477983ca05d492a924f2466255a332c1e524c61de44ca465f8ad219922a8c4f724d10d767cb88f50512494a09ac65f225d043e08785bb1e0d043e2dd8ed3144612640ef810f026a3cbc90f81df093216ec7698a23021e04d479785512392171c11d90e7041a3ce473f801f06b915462dd8ed3021e077c24c8a23110604d47978f9521da494c1398109136a14b412181fb12e2036c073912f10f210042a84971899e112c2ef90ed0a5a41043c585c7239234b40fd8243055205dc2ef897103d202448a68a17140e198c8f890b3141d25c64b889750126198c8e78a0e9f2b16ec76985c703ca07c412391dd12d21b5c33b86730cc2199c7ca873b13693e560fd9005225e407450780db239e265a797c5bb1da6220c2ef844b099e171c7cb8f2f1f2a43b413a85690cca26d4337c0e501aa3cc2332c2a90a5a090c0fd85b50cca19bc81cd12f1f4f051c1294f958a36170c2e381e503e2091c7d289971f2a4982797cf9711060a7c86181cf21da49740ca8fa6826b077c24c85bb1da61e2c09a8f2f05223cd209ac5c30b9a171c0bd8113051e40e409a82630346034c0668f9f1d3248f481d4f2f8b763b4c511810f1f2e146c44184990b8e430c929843d1e5e08ec8668fef98ee02946764f2f8b8e16ec7698a2311063e5c8618177136a090c7978feea187146c0f281f1048e3e9445791151f2a265a7cbd24903e2492a087c5bb1da6077c92f810f2116487c2dd8ed32186170c2e390ff04e6165428c873b2186288c81486551369209e28c8594821f16ec76990c31106288c24c918d04ea15a408788270e5632fc21b8f9710a1209e2dd8ed3218615a413a85df0896170c26785c70cce419c295852d104e26d4073823b01da07e473e8ee304a60fec4288103223a0d9c21a410f82f616ec76990c30a36177c22584cf0b8e091c0bc90690cee19cc38e906721f614b441389b50aae08ec087820ca4bf16ec769878b03be12642e785c30b9a171c92f908b231a05ec089828f207204d413181a301a6033474c8f9f02d648f604e873b0ede082a8c6ca230a36220c2ef923d21fe10f41448f2f2319497e2dd904d83be170c82650ffa4be1ffa7d3c88324a610f48768fa7021219b437786311f6602a487f50c3a186211a936c37f070a27ca76ecedd197d49ae1bf89f2a15342a48ae52699e3a)))) (q (q (ReplayFast.packedGroup 6 0xec21b3c345064e0d9a1b4c36916ee0c34553436986220c2c54d436786ce0d141ba8369086a05741d8c3b10d450da61ba8345089e112c1b387d50b863dbc2ba4367868a02cc1ba90d706d2171c2e1836720220fda1b4c375068a0da40b08ff686d30dd405990d7068a0fdc2e083691fef0c9c351436982ba0da421a434581661134227844b06ea0d147fb8a63147a431c87683f70b7221f41c384fb14e1431e7fb90c6a1db1134225844f01ce298a86bc3f507e605842e38370868b0d147fbc0b3075b0dd460d434581661144226844f08960dd45318a571fee0bcc1d6815501320da486b90ed068a00d436150ed889611342278a6305a645e286bc44b089a113c53182d322f21134225844f14c600ec36143ad88a211342258a5706ea431c351844f14c63fdc17882d306521234226844b089e0eb453150c7889a112c51e845114ae137c8764ff7889611342288a57089e298c16980b306ea3fdc1b885c720293fde225844d08a2295c2278a6301660dd40b08c1707f2171c29d836b065212327f4c36b09be21dc1c38a689f3b0dac1b685c31fd13e0e216842f0b863fda08fc11f1f0502ce20980b294bf1134227844b0826298a059c44f089610741ba80b308a229441d886a306d6027483843b1889e112c2288a51089a298c3ea85c31a5a0ec421645758aea15e4246444989be1a8a059c451089e02cc7ce83270896107452840b3881e02cc7ce832708a2112c2088a5e81670b447ce832d0896114419384172166151c05984490a3629842b883ab1d56056c0af83fb093a12ac88385eb0ba13e768638417089a112c86b80b3147a43b4225844d14e63e7428d8a749f3b112c22684511f3a295a876ca71070e21f286bc419218f113c226844b083a298a77dc4931df5430e69884ab093a0dc2859c49b0a761232856c5eb09f541d60da8ff4800711442268002a0cb1b7c220504d8be611aa25bc451089a017425b8324871b19f41c6902e80071a3c2ff869f0cfe0c7c00182dea083114422690409df70b7c77d903b889a113c27f83a0a06b113422784ff205e443c1d0502f889a112c8174aff889a113c27f8aff0e3d40be2c2843e95ff3bec1d046cd889e112c204901f05b71ad436440b385b62e0c81a80b315fe1144227844b205e2f0c5e784090d9a1acc1c5c4f307151a0636786908cfb114422684b306390b6e33e82db178519f681a80b315fe113c22590d10cf90b6e0598aff206a40ec5da803308a2112c16d867f0d0217fc358838b09de113c225904d172212741f584ab083628da826c44f05da2c4a820c05b063d40ee01982db1df6407a81ad03517060c34558503581662bfc5588311178640be226844b206a0eec8178adaa06b2f3c228844d067a0eec5d08bb509660c7474f901ea05f2f2c5da8125203e443c2205021824a110280fc44d089e02dc1d146af863e0e3634586d881670e345c183c9178602cc5d0901f0d5e1b24227844b0811407e80f8ab08d5f1144226868b063a12cc5e740b3871a2e0c1e180b320ae0cf456d8ab1089a407c053885e81670e345c183c3176a2f3c228844b067a2b6c05984f301520e3a059c6af0d6a02ca59cc04305d502ce226844f07460e8485680b309fa083459c438d956200b4056901f08a2112c1c686b10d020b745e7501f861a0c445c183c91785403e25983229feb00f40c64fcb9f7a03f274bc4191d2d3eee8d08fd707d13e9e2f184649e6705e47994f9b856614e42e84c1b830611b260bc53f07f1305628982088a23306c60b830118291436288850d0ba11d1e24e87471d593e5628385050ba13e1e2ba910c9ee315cc1334251a05e09425a3c41f20a92d165a38b4502d514d629a853309193cbe85d8eb706413c9e29c873a9d53178c7544eeb8bd21652754c1770712119a753c4c91f9201e274bc53707f1397e24184aa894312842e84deba26212aa040c081083a05fc50ec0d514392c2e12189b4944b41945124a1d9e2a04da4c3ce4b1cbe31ca439c987143904464398dea81a707742759212819b034c06682b51ea205ac0888f9e944b27fc13589ea942f0b441668348941f039407b4a0785a20b341a049ef893a12aa040c41d1ee205fc23785f3224602040438e9920692766295840322ad26be4d7916d123526be4d7916d101926be0f8916d12611dce3b98024935b120c3a3499589a2479a4bfc2fb008e1a8a0a0c2990b3904d60a18141026925c614a8fae92cb022c09e4957894a3bc2480c183084217cc753478f859e1e3a477c8cd13b209e4505422f845e4862462c5e30bb22892461c8d3144210ec50a487194e229f421d88ee909f00ac84c484d8bbe488a41fc53b233920ce2ee9214904b13647c343b78a760eda2abc02d20e9150e29d855681e3150c078435388a20d4a1eec44d07b90cbe805832e8fef402c74b478f893e12323bfcec505b11de60ad84308d8f0b84354c43f0cbf1b74341464f893e0d84276463780ba2c2a303c26d12491546913864889bb011431b449981ce0fea1f3ce9901fd0f9625a81bd00b23f2c03b43dfa0423f12137ca49048a26fa136c26f113609b446243598b8e127c8f792128577042c21c9100855314ac8fb42819b16301c1868d9084df0a041378918849b14ac1f2422f845e09c414188c2845f27bc13788f2817b02f428b4229892e193a0c2c18504e2) (q (ReplayFast.packedGroup 6 0xb4404f837297030b4c5404b7d89be0daa5bdc11520152dce3a4877103c21e0a5b6c39506d5167e04f859e96b70dd41a04b519a36348c2128d1e968b04240b985df0802444437586e70dd21c743338ef51dc604b4109821b20792cf60bd91d684a315a41284b35870a2cc6202824722c52cb60b984391e912c8e2098f18963701a419b4b118b723bb2586c8172286251a57cc7ff03ca22ba321d0a30c8611ca1d7c537075d0cce04c83328a3f147c2464af385263272572c3890c5903360bd80cd01f52b5614489e2959f16dc1324ac19e2e00c47ef4ab9a2c223ea555c53707ed068624381a0954b3b0c6ab4a9989c201f2199c3330d452a06073853708320fda1a9c2ad06a6209252fc1772365254620e8c1a921b42340cd48bf834a15ec13341a183421ce245ec5ed08dd1916020805683eb191432681f48deb074c10742f386b60be2097c10904f204ba0b3c4df05e60dc209cc5f51ea5001e00380b502722d6c7888acf177a3fd40e38b230276074c89a86490c3a06d40b3906d00522a920b3c5c5055e0ac409c8b5b02420a7c2df8595176e001c05a8f11159e04941e68af2827304e413488bc8273059c57982690562055c0af82af176e04e409386d59192497445f416785620acc80c8b3102ce08645e04167800e0f3405a4007977a0ac415980071782059c55c8b3082cf058c0b3815702be1b5478886f516b51b5656780310daa2c8c2488951024224345ad812321b22bca486c1bd02760ac4157829f0afe42ac48686fe92a306f409d906d122f1854486cea111f7074c89a46d58daa2d6c0b1816702ae057c37ac21116891b5615a82b1036642bc0ddc2d50691001e15882b3056a001c59181bb15e6086c1118b3116b608240e38487236d06ee84b8b3102c6059c0ab815f042a2d12003c1bb000e2b3a0ddd0ef176d001e248813b03761bfc3838ea10d0e074c00382e0837712d40dd86bb1e222d6a31ec295057d18060fd8da488af115c7e345fd852a3efa2e6c3ab20ad14862fb839909f5093e084824e876705f452f411982320ecc2174459880a178c1c191d28853119436a842884a716a4129427184ea1482125c4a70919083e31e8190816b04ec15882b3056a083c05a8b1b216209c45608ab5165a07345a8824b12a208b459e4271816a2c6c5be90b1226a192430e8b1100de083c0da8a991502065a05ac271158202d40528a9880f700bc091807a816b0ad415881b316da2df41388ac10966083c0da81c716a211645968a81016a42ec5c0861f0e121aea22cd09b212e2e041118ae4816b0ad415881b316da09c45608b110592083c0da813b030e2a645408041217618542fe80b9016a2dcc1e28ae484e30724107c2b116fa09c40318ac108b217340f282b5035a121c15981ab003e083c59681c3101207ec40345cd855e2df413880631582070c159890d0562245c15a81ad090e06ac00f820f0b99116615a8b7d04e2018c56081c3056623e415881ad090e06ac00f820f165a07ec47d427196fa2c6c85881bb04e22d4415982b511f20ac447d84590b9b07ec59644598b8a0ac42df82af213641f2138c2b5056223ec15788fd0b8a16fc13482710496242c596909b0b2d115626c91c488a711541ba85cd0b7a114c22c84fb1f81115622a8ba88a03062402c85fc88ab2f1c22a8b7b155600b459a84910e2e1a243098ff100ad115619f833915aa2e745e382c900b612cc22a8029155511568098b8b0a022f341e083c7079a2ec45dd8af908aa2c341ec8187008a180430190388a03404c5c5848f0a022c340c3849709ba1bd422a860315f20f241e18bbb17620f6481cc2ed06122aaa26ec18709b9404e22b8459068940461a7830507b228a27fdcfdf0e2d3fc60208b0c966b115c22c8303068a2e2a22ac0b7016a1152280c50109fe115659a845517610e9e27f83a68a43090c0fd852d0ad2175428d8521230104d612181fb0269148632e866720710436086866a86d310f40b9901286cf1484246432f856a13a42e84047865e10740234345893a0bd2197c04703060dd42368046823b04741b34047889e112c228834514a228b4023841306d1011e225834508a21f342278a51089a295c02383c707560b8c21a832f0a7e056c8124a5f85263efa51acff10b190d161ba83451ff628d452f43ad883a0eb252fc44b089a0d1452f844f14c616e40238f191f070f1407e4a6589e629c251ac345089a113c2fb8f8314ca28d41c388749f07105c1d64f738b723c621a2c44b1f063dcc226834514793e0e8088375064e0eac7c14ff9864e3fe2808cf730896113c2268a63008e0dd41938f8307820d02198c575091a0cc42194f7386ea3dca7f4c32706813a7e283850922550d1643e83871d6629c2059ce9f2081011e1ba80b3008e11ac1ba80b3068a011c7f485b9204a054c2364fe986ea02cc0238451089e3fa423585f714a621a41c38a289fd3011c885834486cf04640124047868a02cc228844f0896011c52887cd06ce0eac29f84358aea0ed41d8848c86cf02cc2258451008e0d9c227901514a10ed61da8fe886cf112c2288047089e2944059849d06ce10d47f4c53b23dd10d62258451008e1f342278a51068a15d4246836707630cb4216436787560d12023c34506ce0eac227844b146e0d141938047089e112c1ba8fe8808f0dd424e82fb008e) (ReplayFast.packedGroup 6 0x39441f184ef1c7a0f6c70e81c121910f6e16782cd1c7a003c18182cf07b635b21f1c00f06060b3c16691231bce0b5c70e8d6d1c7a0f6e167802d002e06340da8f11038e33346cd80a515710b5e13482b902720242007c3db059e0b341688c5118aa003c16b803117b230ac5ff814d0c7e191c381849922460f8c7888511042230f224cc2cf059a005c27784991c79003e1688c55059e31441ed82cd002e2ffc0a6863f0e06003c2778e3d0922126625984c7084f06d40c6400f859e31445ff814d0c7e191c3208045030e0b4462a82d318ce0b341618017224630ac0c683e30a2202e4108800f187a01740e38c0c87c7005c0c681b505a2315424580230416083429c8249047e3c4c0a98c0d1dde06743c543db891608ac011820b059e0f6c1818dbd1bce08b46b643db859a0b3c2888c2b045a2ffa1cfc5f31f150d5624887168637124c029424d9d9e0b7a0c9c5c10b6e158a0a6c497032503762e0859681630f6c026c04d02ee179c23386ed0c420374058806f142d0376270808f03b9013625481770bce119c375871d009a1f248f483e30f25013625484eb02ee179c23386eb0e3a013c0268427171616d41f185e705860b3c169879f0f2a1d043cc863501ba12643cb40dd82ee119c37386a70dd61c74360869705ce05344ec905d049a03741aa831309aa135c249839f063518d629482471dcd16d625484eb0bce0b3c16991e90f9e16943ec84cf81ce104c1fa44278952179c3f583e323d21e821f1c48b00460f867f28f45033a08321eec07d09f50f6e1ba838506fe0eb606d87be852f10f421b829683e712142558f85012302343c580910f7a17ac3a482cd05a22e2c50b8a0706821ed403787b706ea05dc3d78c9d03e61d8408584391dee09a42cd857304e61e8a0f9c08d03e50d4e1ca80da812302443b0808d142e07ce0458b7282fb0f6c21340db859e0b445be4091812205bc3a4409182fa0f8c3dd85d50ea2133c0468783055a07cc39f87b706a61cd4334905103f216d4084809105a20b4c31a80db0f66037c3c883ad0f6a10b42e0823a875b02343c182ad07c61eec0f985d50ea2133c39f87b706a616d40be8109012218d406d87b30dfa19c4167843b084e0f741f0841d1cb50d4e22684510f6a442c3d8417d8e7e1edc1a987b301ce05f21a9c35302861d341f187bb0baa133c0468783055a1d440f982d305a21e8c08f87b5089a1bec36089d90f5d0d4e3a6875105a60b443d1811f0f6a10ec08583e30f7617540f9808d0f060ab4267844d0dfa19c42138f690d5a16d439f87b7012218d406d87b3075a0d4a06dc0db02f91d3604687830e7e1edc3d8874d0f7207a43a4475185a20b4c2b48ba88e7f133c1f187bb0baa07cc0468783055a0b44169844b02e610f439f84630dce1bbc37e90671751133e0468783059e0b4426784d309b21ee45b687b087c702445db87b70bb210f43a887b50ace0f8c39fcc9d0f5d0f8e0858b810f6605cc225808d0f060ab4231873f0dce1b4c21383e30df212a426987b8812302343c180910e911d465db87b7059e0b44169811f085a402c2e1815d06e61ec43d18279087a04842bf82cf05a20a7c3168e1f069e38923a6c2cf05a2137c1cb836a8e873e1489142bd86f2095c15e44178ece1d743b6437983020394588823c82fb0b3c169841707e9043e3cd90b90fa90236087808d1f0a05f489142978e862dec3a8417d8eaa13ac3a6874b06f20b3c16882d317021d3c17387a90e8605f47f68e571c9e394c3a98425087a1d4485f875a82fb0e6c84885fa811b043c046829702fa0af424582cd05a20b4c3d485270f3a0f523d4c17d1ddd1e7609983488ebb2ef43f2412f852a1672046c10f142e008400b808d0eba0b047d6806f0ebe04bc3ce87a912e21eb23d4cfb30dd23bd43b5904322061ea23cec75f0de205bc084862d04e61f7c21c91031ebe18ac77a86670dd24074232879d0bbe12a43cf47df85a20b4c4b887df1da616dc216476b84d2416a097c6f102de3eb403787ab0f3625c43f28b9d025e18ac33381fb20a11d7e16682d116b51d760108017142e02347d686f10eba1d7c5e091050ed52f064b882710ed92ef621c87de8f531ea4081900a977717bc7694b9d9f5a2e723b3c767087610f43ee47678ed210dc3b34b9d8de22e743b4875f0eba10dc13887670ed6402c0a88eee973b10ec21e87dd0f561e6c805827102a23bbc3f14771833a073a230c0e707e907ce16782d30a5a14ac3c890b90f65043e5de84ef0e9213ac3d881d1059a0b441698bc10f6e05dc1bf834900de1ebc087877101161d840f987bd173a10f43748ef5025e12a45e641f3993a0b44169857f03e610e45dd41f386fe05dc04984610dda18840588da503e613243268700821f2ef45e087b705a20b343a487af0692008400b81b5011a327427587b106fe0b3416984a901aa1eec1e883d50bbe297c20985190dd6043c3d94da5859a0b3c73083031c992e767d9904b17393276169840507fe1eec54087b2979b1e8c08f87b5240a1aaa5e0c5f71f19281e1cc8a06977b2ef45e087bd178f17b47834bc1977a15fc24582cd05a610741e78bb70a4d2ef650384eb07352eee85f87b4976f060c8244bb18a4a46ea5c5c2d105a642fa275c4eb17152ea63d18567023e1ed25cec7b516f61d822d2c2e71f020ffc2d24b8b859e))) (q (q (ReplayFast.packedGroup 6 0x2dc226ec047174d13560238b2089a7011c56544c5808e2eaa24cc0471729122e0238ba28913011c5d64485808e2e1222fc0471749105e0078f5086ef0ddc79243e1848619521e8c247245d080e29e8202859f0ffc16743ad8556198a1a9c26b24b90c2e2f091e885af124426242d384d609043004235808e2d620eac1d504690b462dd8fd0859b039c74b42c383ae16ec0aa8eec852f3dc414d425388761352119c1151ecd07ce129823283db291c46f843b1479047e62f81ed023e0c2c1808c4e83db047c6228305188d047e1848311061e38e2087ccb91c56049468e40db82e605c40b788528163124c16f401789b2480a007c017023e107c007409186e60e6a046cfd71f01013624b80b709b9008e29c823e804300b4587401d81161dc200bc0170eae036c00e80910bde060400b8f850c7a1f9c0f7877a803b12242458017090a00748f580db178e1f8c2bf811f0eae16d40f287e701621e3200ec01703d61d5a00bc2c3002e008400e87c105ae047c3a780db004615fc12391a303ca07c43ba8787009a1f5a011c08d01221e1c4b881e10ee900865e380da803b005c16187d4802f036c89185eb002e2f1c3a9852b09161224242801d0eee008c0488175004209a4135859b0ae61eaa011c1810bf9008608f8091048e45ca00ec0db178e005c3a981eb03e5005e3af801703da07ca00bc0db1716047c011801d00420b3400b82d1052e1d2c3e1817705a61dcc1a4806f01161d8c7ae82690b3a146408788f485a70b4c0f0878485a707ac04642978e960dfc1c487bf06a61f1a0f6c5df02f214ac408414384e610e45a2412b8bbe4442087c5df22221ba477a81730872042c7ae821d0255036e08787eb0e86047c048800f048e178416187db0a5610743f287cb02f2451406d83830fd1043e08f82d3001e043c161841d02860a5c1d687d90a621e7c0f6809103ca1d5a1d6c2c30a5614b43cb87c105ae0f44379867b073e07b4048439f84fe091c36b42d7870a1d3a14bc2c3023e003c20e81430bb20e7c16b87230dde0f441ba829723e23aa41c283ad0f8d0a5e08f82971e9a07ca1e8c5d9023e117c52f8296873f043c161811f001e10740a185d90fb21f241cf83d109b2025479243d1821e1f3c3ab81e906a61f9a1cfc3850ead0b5e08f851b0a9907b6245802305ad050e3ea87e3023e1d4c92781f2821f047c169800f058610741cf83d103e6146c2ea811f04fe043c27587870f1207b481e410f823e0f8408787d50f8a1f348ae87230e4a1b1433d89d9028641a21f0c27f023e0b341688b5b22c50f4608f878d0fc61f24275808d232e1f3a1cfc48b00460e7c3c6808d04820f843cf439f8916008c1238243011a02443be82d786f23be482d42d3802e063206dc37506ee036c3e842cf89b22472161c4130931043e16782d30a5614b4087417d84f23d2a08fc3fd09320b5c1fe863f073e047c25487e0823f0b5c1fe863f073e18ac3f285db05861da431a844f0916008c16882d309a6175c0be811f085a1eac10685651e9e1e6c298926682fb0b5c1fe863f073e18ac3f285d709a60b0c3b4828905a60b341e785190bb618d422784170fba042c2b38f1b0e621cac338817d0df10b5e22d91ff0c6a0ffc161876305ae09a409c827d01210b5e31a83ff07fa0b3416982d70c560f3c1e88519018e1f2c318c43902e617648e1462b87fa2ec216bc6310c56179c16b463187fa46ea315c5250c6a0ffc1fe82cd05a60f44318862b087a1f2a318c63507fe1f0a315c0c70a320b44169811f201610b487481030aca3d3c880862b0c62199c398858d0f5a406c3d0463585860ff416682d105a61d941e783d10a32031c31a87d502e618fc29287db087a176414491c30fa6047c3d390e91e463d3c0fd87968c7f47fc31ac2d307fa0b341e7848b0306412445e852685870ff41614621848241a216dc40d07b202e428182db0749176e15382ad011a1e22269c4d109a61f3427587888b6b07c40f4808d012244143c644d78d5a3db226ac5670bb6163224cc2cf05a611821d4c44f089a0ea2213c68b21250b5e882809085870b4c16680d507a1003e00b8427059a0b440078e3f05ae0b3c2428e49096612ac27782d31c8e38ec1618d69030e125c24c8e4b09fe123c7664499801e0b3416782d7090a392425584ef1ad2126471d848b004613542bf84c90dfe18ec0a6822b045a082c6db44d585ae122c2934499859a003c6ef43e3814a016c03b83db8c2e182c02842d7859a003c62482d11c7e005c6ef8d6905ae384c0c68f11036a071c6638e491b3200a405289172175003e0078017031a0f6c1f1849920b60244923912504fe09ac3e58fcf0f491266007874a87c7003c3a583db187a00b41688e23002e06340da800f014a32ec0e48e331b26124425987170e7a19fc045868b0ec638c421d8b0487b7005c0c681b507b6003c1688f11038e0f8c26a80a519a6326c67384b30922126438b44d598aa2f646068c71096600c424882df093319fc3418ea10e06422423943e3801e0f8c5ec8c0d18e200c483c849121d50f8e016804300aa183430c91ed19ce41e46d143db801e005c16782d118a2394401683db1c3a063478881b5199a3974052805b09223fea1edc2cf18a200b40078e5d002e06340da82cf05a23944259873d0b16396a007c2cd059e0b440078303005a) (ReplayFast.packedGroup 6 0x24fc4668303068e2a3479582fb06c603c479c8956919b24744668fd523c9247654b81b51fea07440df8a85031a3ef449f8f93125a00440138f2b00822a3418190c50c8218448798055123e31f20e0c9ab048627f20dfca97036a07040df891d1f7a08746444a97836a3c2a54ac74f0b352a3e6f0830d1bed2a3671081c3196d2a1670a81c3196928d660f8dcb0606373250ecbd3194a0c0c6534a179b9e307c1868dca940f307c6e5830f1ba127666028d81061a35fa13bc8d504ee277a4e2c0f301ea05aa4d9c041015a47b24abd133035e098c243820a927f31040e18bd4925724ac65c492d991a070c6b2492b8152029461c491f83860294620491d923a07040df8cb0923b328c0e18dd4922f17a42cb48cfa18a41dc32048cd836a416c4d7468d82f61a32462c205091922f670d8c390606384241fc3ed072a0bd2408d03704c90dde2ef84050a560dda085c10b0ace28d23fdcc9720f11eee6878d0d1a22341c3dd8d088fcf1c942ca47cd8aea1f323efc3750fbd1f4e12189b286f70dec3f347c98fa640a41c2902b0f92091437b47f7834a130a3f5c57508591fa62dc85c709f508fe5118879080621ca011c023047e126c255437f8b16162473d437b86f60dfc495437b923e0dec49b47e7a39620521bfc37f125d1f961e483bb1a191b8637087068f770d3c1ba87ba8fc71a2c35a900f001a0e8a3f0c85d03ca27d23ddd011060a11743dd8a2c88db11b423581550b7617dc0ee88728fbf12a43eec9011f811f6e27986468fb3172c2df85628faf14dc8f747d586ce18e23e9d237205209044e244db8e7616e429e848d09b613ea3e8d0790a0218523e7c51304151f3625e83368f97162c26447c9906a0dfc4dd46f7a4d6212a163c2c70dee29841bd88868def0e1491c42c790ce28cc1bf8a46809b0b1c026447f89fe2d321d3c4b321250b2624784b30592109427f86f708fe1a7c30283a6809b13fc247805b005e12cc02647c785620a7a3e2c93f126624b4200892e8f8710f421b88dc8f83046c08b80248f7f158c299820a832f00a40cb47bd987a0c0c70e47bb88da11ac0a9905e87bf0f7c7d947b9870618023dbc1551f1d1ed615980e502d51ece04c839a876b0bd41da8ed087630eac1d847b18306039c92647af88263f8a3d6c41703b51eae0e48f0a8f4f124c7ac475f8ad209e41b4415982b21d7a1a1c159068519560ac86548f4b056460a400f82b2003a197c159065d1e8e0ac91128f4305646f5450d82b214323cfc1591f291e760ac8f9a8f370564898479982b23b5a289c1590a251e5e0ac8fc28e5b0564396472b82b21caa3c4c1591d691e1e0ac8ee0899b056426646fd82b21bf22e8c1590ba105ae0ac816a8deb04242b48a348c7314d42b1445382b21d7c17c418985063cca0b4c10b16590176164818700ba1bd2082c05903120104082416586121e52082c10511f50566229816502b21e1c0b485c9879203da2dec68b0d6a43020b4c799019e035c3c3841f0c722a7459f901302ca16f40ac85c91f7a08fc0b480251dda020c3c490288c731e6c3c38799077e1e5c3ce821f0f3e2a8c54b8fbd09fe07340e38a8d155e2a1454784970c711e7e2498797060600b483f479d8f0e1e641e5879715660c0c82c8b148f372a543cb83030f0e1e641e58b4f09261c5c3448613005a3b643cb479982ca056407b47978f0e404c5a08b6b0f2e0f2c1de8aeb170e00cc05b87990d1218a4065821d024a2d5c7888ac68f33404c57580330e3e2e3a3cbd01316d62d045c9879704422baa3cbd0131682087c7de8b571e22071c5638b1f21de2e3a3cac3d905da2c1c83747938116466a3c8c45d10c11e3686d833685db0f6417643a7a01e00341d3478b90061fec21b87fc8f130294562478782ca056407f478582f2100429580cc8f07457c189477d838613d23bdc5251e791dde2db85c120d51dd639c84fa810f04543fb82e3010d1dce41f921287eb026404e873e83eb07d407583f48ee31854836476d8a6e158a3b3c3970ecd116612184588ed305ec50e47678bee3ac23b2c16f12751d8e1d583f48ec317dc783416982ca05a4025475f8092446a3aec06b098206ba086c10d20391d6e04e80248a770eac8a990248853042c0b9842883eb0fcc80b853b041506e60dc81f522691d5e24e804b0049115645188b5119a11544674755881e11bc0a990248d270a6409e44a18d26053224fc1c71fe90d0e24f84a0810f04543fb8327010e0d0a066c247215241a2007c00f0199147e007851e8ea7003c80641a1801e0682125c00f04950d9e0078366886b003c21a4331801e0cc22bac00f0ae91d4600790b2823b003c08e474f801e255a29ac00f0a691d360078f8887cf003c1f3474b801e48423a4c00f1a591d0e007913a8e83003c7cf473f801e409a070c00f01c11cf600790008e73003c7a34735801e1ce2395c00f1e051c960078ef08dfb003c75140e9801e03a237dc00f1d3119a60078e9a804b003c012448d801e12320f9c6770ce6198433381f28cc746b48be4655801e3ad425f83668c8f1614264463f89fe18f684a90a721e1094e14182528c6b0a447da42bd83020af21dac483076915c62b885948c57026c025401787fe005a1d7c411075d18062f391ae82cf02740b345fd892644e22edc5e711890cce27183328b6b011c57744eb808e)) (q (ReplayFast.packedGroup 6 0x2725d2c60114be27f2547ca8f213e2fec0e98c08951f300c0e98c0e85af0b5c38f4229814a08a250bc3031bcd027604e92308c8706d42778ddf1c0607246c18aa50c86276619d8dec936706d4277808b13662a3c50b89d911e612d44c683851bba2e94613498da46a26343f949b391ca26ca5e0cbcd17b230846a98bc11afd2f6678b8bb10d0612d43818d850c8e36225e6cbd3194a32540168bac837313bc6158e03195a02940e381b8978302945a04bbd8436369a5d8c031213d2eb625a909e8def1bdc4fc4bab8432088c67d42d79d8a0b5a5d4c43b14e52bbe291848c8a1b2bbc24687510a192e9e0d2848c9367373c6a88c1f1b9626cc6ea4ba5805a427a5c2cdf3015a0a1a4edcb8513b630823dec7bd1c252e8e270875292ff25fc1a2477f944a1dfa5bdc2b10a7e1704526851304c11dfe3bf8dca830b06145bd431b958e0c6a5cec3c51f9a3c621f3c18107cd2e561e683488f3712741b941db893a2a320d4c1a903b513b62e8879b09d92e4e21286088773121c19683b88a8b3ee424643438ba20d0c2a24b8f919a08ea5c5c02d00662f8225fc4bb097e1e2218dcc2f1bd23784705804306352e1e21d887c970b0c3c1808c2293e330b42c28c2e84e709cc14489f096f72dec4f08279144d239647289ff0512232a5b9d05716e5239613f827d11c92e064ff89f9086e27da5bdc18511ad238e2ba84308c0f171c5624277817e238a136c26d04ee181a149c293027909768b7820d04ba073a54ece8d0a16030405f8a9d04112dce895829e897b1d7414581b2897312e425e4b7182aa0dca091ce2b19b6048c69e4b6d8b1604a47534b6b8b8e170c28b874887730ee41e74b5b8e920dc25acc8cd0e9918262398609160923ae22d88ea876b120c1da4429887210a2043c395010d2a8e0aa8ede850b0a145514ab982c62ae25abc5dd20b907de0db81f68e8b07243a24a7d8bba29f22bcc1731d710ec62bc83b08c570e0479643af81c618aa075c0eb075d2d3e2278ffe841f061c107490d805a3fea321c4910c8523160de890c829306dc0a44117822e23123bfcd7d1baa12d43bf49c18a2e2932479c8f304fe2702074c0e904792d164de89f711961aac4ff49c18512234a479c8f304fa28820e0c1c104822702114c2291afd276e1848dd8845337641148d5283732a940dc8d828a1b14341fb48ef838e4702133c1a304cd2316462826491c703040b54455a1763f24765401791de005c22a82790bb205cc4b082cf13b522de45b88e29683074c0dc43b7840e0edc1044959934225644cf827112cd2c7e2ea851b0a9d24b64968a46918b0694462826295ab0d4c56a4a4d8e722c7a45bc8c111ca09c445b49e9949a238c31689e89237246c1238932967f127407882f48453074c114445788ae1742596cfeb1dc52a8e55190fd12512bae51a858702212a8e13f827d113d2a5e2e08aea93732a5c18883071c391f161fe8ef30f891ed63da916f1e890a5e14b82a48eff12443bf84c68f87096c1b147878902121c2a2878683db07b43e188e50872290208ec11d085d005e4ff8a0b1372284c00b897c953b0ac40b542fd8092039c17e4a97986a0c1461e49e5897e06b246cc04300823582331c49b0a89006600c8f2a850f0c348f6428584f60a1414388d885f71edc0eb41e383c608541108cfe83c735041098dc483bf126c2098544836f06dc0da841f1f9506de0da81df036e070e7de81ee836f06d40e1919b220a070c0da919b1da617bc55185b70b722a5c33181b71f7a1cec79c8a9d05f60a340f142fb9546198c0db81b5031a0a8c28d82430026423c86690811ee90a862ef8f432089070e0e181b51f79070e0e181b50952077c0f7c7b703b907ae20e80fc83872a5c0da8fbd0386078679c8f64838706d425481df0a4206d47fa81b5036e3ef458084a903be3e1454b80fd03de0a842e8852909f60dd46ca89e50bbe0ff48f284a503d60634152801105f6070c0f08a0f02da119c375871d0a9a146476a41eb836a06dc7de8b010952077c7c28a9701fa07bc15085d123ca0fb407881c303c3365481481eb03c247420f7c1b7036a07ba590c5f7030647f258fc4c309190a8625285c10e9e14fc1504b1581c23cc253ec5df0baa29f2588c5910f41247e1338577123d29de3cf8526916b235c12188b491d729dc21e843711d52c3e2e385bb0ac515ee2bb857b04952a3e5478c2e960f441c3954aef893a305a29fc2b10ba21e1c29f4aeb89861d42565c30f06223772562c5c11589070e50e81c3158f378461783031bd1234621e88d0958b130c4664ab9817e1f3a2bec57d22ed2ace28d8858955f0cac35149e5a3be07ac8df49bd93fe146c4fe492d93ca24b44de41ef8bd60a920f1c27103c6211c0f0896883c707bc0f1881e835706ac009818c953b46ac54e4aa3a2f607bc0f18830953b20ec0f0895a951b056417d4a85831a004400a90dd05f1255e1f5921283eb04fc0fa453f8aee123222bc4570a7e12323e9c7d3143d24fe0bb86658a5a090c33241b1890e06c2496c2711489247e2bd848c923b17a42b848cd8a8214f42464433823a10ca25ec4bd0ba122f62ee85df14850d8e2e882670a26151217fccc9199e2f720dfc8bd037e30d417f8c32837f0c1c1868e0c836f06d47fa8a97123a06dc3ae818d1f7a00440098015035e120425f81bf150a) (ReplayFast.packedGroup 6 0xd4a0cdc0f309ee0cec0708a9707f5050e0278f85021a0a1475780c5004e129427b84f9210e3c340dc814303360a04113c7c3123d066e134822f2052070425284f709f2039c28684871d2a247c14f874f0e5a130c29483191daa14641e282a11d5622cc19a41438382129427b84f90336050c1ee87bd152a30520a1c1cf036a13dc27c84ef01ce050c28685450972089a0dcc22f038213e41ba81b907fe101416b8269045e070406384a509ee13e41ba80e70a1a121c74a891f053e1d3c261831906860eac7554343880a0cd412085e7139a05a445d4335936e27840fd853e837340a406381cf00de2a541178405030b22cc45a85a3144d043602782851d5e031401381b51f0a13bc086818507fa0f2c0dc8f11178232c48a88d5b185e378470580310082014477f85fc837312940da84f709f2073c54a83dd06760dd42778b7b0efe28d4479801791920e5400b4185850a009c02781850c8606e40e741859e1a421c0868285018a009c02784a51f0a13dc27c8185019e1f3c48f8281853e1d3c2e886630a0a3b520c2c4a5036a13dc27c819b07ba276c27c84ef152a1dfa086c285018a013c01381b5030a3c4408684130371043613480e7018e12947c284f709f20ff48438f0d0a1a121c74a891f053e1d3c39684c3095a13bc0869151179a0294140410d86320ff41ba810d13b61d8c432886110be210c3fa83350a920fb2086c3fd07e20cb41e78519066a0434202884507c220e2086c849107a043443f4335906a217c0868842830b0314013804f094a073c0c284130c8506160da8f8509ee13e427783fd1e1a050c0cd877f030a281a142c04f004e0724062818b094a033c5d1839506923b4479d89270365089e60a8e23187a384c8ba8e32830b061420288f283bf307c0528ca282872e7439240c5804e013c0c584f70f6e0a140e3834303be3d14078873b0e962b14466814307aa3c0406283350049050e0ef80f101fa013c50781830e7623342568027050a071c27b8ac5063205b42948f4503f20d0c78882690f6e3ab41fe8b011e723e1427c83750a3229dc1de82911d56089c0a184290ad6195c0f28247133d195e1ba8977142a2774771866d0d5a3f141ca8a048ad70a8429f860103ca1b9c4b588b113321b4c21c8f788a7f235c50c89e108722cb47bc44298852214c123888488530d8c42b8801109221fc2f383ed8ad610a21b1c5df1e82096a0a1c2292486091c4fc88cb13ae27dc0a189f484b7177c2a6422990ca091c4254227804e06d40278f8509de089c5638a1d176208a4610422786ea089c32d86570dde1c6c2a98a45174a21920efc285009e3e1427c84f7004e129412d829f0e9e03f458085d103be3b521a9c2a10bbe090c1238221116a05a44d841df8f3e077a12dc1c701fa2c0479c891f04b6104c1b14343809e009c14281c716023ce407e8f8509ee0d0c39d8b3f06b62b121a1c4a509ee13e41a1829f0e9e20fc2e843438a7e247c2e083ed0a1e0d0a142c04f16023ce4252802709ee13e43e9819b050a3d1473e83d4850b013c7c284f909ee2c043e984a50e4a009c79c819b050a1e941a98725182a1e9417fc2ff0442085467e42ff85fe349a2a2c33b152d0d4e9068a2511922b1c575835313c50a16142804e85ff084c6d8428581c203f20cdc797174e1512070c41307b9009e0708fbd0336013c7c284f70f6e3ab414282a5053615fc12487991e2206dc48a891b1e8a03c40c68257119a004401384ad20e2245411584ef101624ac17f80a517ca312c60488c518990bfe17f8cc3191e1324764814c925713bc84f82ff014a2a3c63a8bf3024a223a405d14b1015231609288c4850b013c580819b1f0a13dc27c84ef036e245439d849b031a23343e98027095a1c94142892b213e345c1108e16925738dc1108d2490230c0c7104737806600b45f1419b809e3ef43db8ead031a009c0088b011e163f2c7c2807f036e1cdc152829b049215fc02787b71d5a13bc1ca8f2b143a2b1c26486ff0e0e3a84343819b06921c7c3ae8d7e8e6f129427b84f90e6e1f4e54a8a768e6f13e439281b71f0a0e5439b47258e4a165a39bc737158e2bac8de473788260bd21eec3950689013e027834a85af27241208a1085032ec4610426182b205ac2298099004908be3e98241048e2742070c17b01c1040e49580a9015a2f5203fc1b723c1013e785808b00fe3e141ee8f0b180607040e48eaf2052073454c84fb215a17dc0279019182a08bc1408d631b5e074c1168953048e2572027c5f70ba6031c0e48eaf1f0a40a481b81cd00de13bc40882612196040c86689b3009e0ae447988b50e6e10e44688a1a809f38b41408c391c2238bc71584b5009e0b5a4d9c0ad070a23cc1408bf9187e310462181d30b0a268203fcf8507ba3c2c60181c103923abc81481cd036a13bc79c807f10222a6427d90ad0bee08bc4d98c1585721b540c28289247d26ce71682811a3a384425a8033213d08be0568385045e256414081d317f10f7678581cd03920f742f585f71f0a26ca025c6fb00953036466873a98071fa439d4bffa2ce1322042c8f3070a263203fc08500fe2fee37d8f308a8b1e5c2a240e181aa038407b4bdd9d8232b216bc58505ad0f7675783dc97b31d3c76a47c78f8e29da50bc9db1856285c6ef45898366073a077ce091c161624703409d81de))))) (q (q (q (ReplayFast.packedGroup 6 0x42142e540078102001a06cc88310f21004511400780de001c55a8133210a171415885bf05660ad415780630b32466c4da888301a6172c21e80d90116098422b87f08b972f24599821916bd036615882b5055e10f406c9199052f2d942c28b6281b303641ef406380de2ad40e68062800f421400383c90fb1001e09981630b960ad415783c90786001c1fb823e82bf0f0c4e041338b9e16fc27d833f002d018e031815f055e04cc14b40ef81de375c6e985851ba921167ed8c0c908300c47ee483f81aa20de20f80fc90173a3c3df43f39fa61ca20a1c14307e51a4e5858a228b131274841456f861e19121edc3db0ade06d40e681c71b9232846bd8c1d0052029483c86151d4223ec6a7456f87b615bc7888ca08adf3fd46dc80311f7a30740c68d011a9e004c0db8149014a213c306861900ee41e402d8d7b1b7e13040f781ae87b70f6c6d88dad043a3ef468043db9b6236b41ed8ca1006e07246e48d7b0572353c0e9905b0ade371c2ce858b12f915be05e82fa87b730746a78029036a36c4052804107b601e40948dc68533029428741419756483c68a40d9811616241a440d182820a643bd856f09560a6404586931d0e3a2c06880d9079a1d5c0e7806b069103762dc80dc8adf17ac14c8a948adb16542b7856d04951fb61c98ed08cbf197c17047e1967e42e23e7d06d1f9242aa3e3c13f20ae408a3e1c73f1eed1d567c987468aab12a48cd430b8fda155444987c709522274185889516421f0a2aad187112a155416088988aab1d542aa430b8fda0ff420e889511320e1418547c783e2226a3e1c8990f861556202830a88af07ec595430b88ae226c7c288930c021bac38e85e7095222747c288930616224439d8529048e155222bc4ef08ae2eec3e3889d0fda05dc8d086f30cf6227c3e78891073e224c37887ed09de048a3e9c67f05c11f3e44f87c7113a24fc3f647c7a20a1fb40f888928f8722643aac895070a1fb20d8c2070412007c0d844ed897213b2179c49d05e511be1d5875508de17048a44783880614ac17387828997162c26547b5926220341c4892e8f471f844c0479991c21fd40f888ca841f177c2f1894c808b0114107478d91de0a920dcc78d04fa06e23cbc573122d1e1e25a87868a1f00a402843fb8ea20fea060c50b01810afe7a2873b0b72143c3da82be8f1b48844654787891e2b623bfd071023d1dee292859c8edf00b484e442b8ef64152061c1b3069101a6061806908561e323b2c0d5223e172207dc6fb0e7e03ea2e4c5c901fd1d6e3ad824111851d6e4e988b90876272a3a5c125088d14fe44b853e8e8314b441b4227844e2212396c5d908cd1c6e4288853086e216236ac8d124151b4e49081e5120519b68dc881483eb405c0fa4663903206dc763894c8cb720e47be88768caf204c40a84371035190e225844f08a2294228fcc65014a337a197c51f0a6a0cba318c0a519050cd623883348b0330fc0528cbc86bb07fc1ae42018ea20802149c08b052506a604b81a88ad717542c045498b262c42085c43b0215041601481048a8b0aac5a742a1880a0a8229fc94b128210ec44c435386a623c447b843711d914f64949141129d0df6586837d102a0e0449b4505836e242c40d81e9129d066602c906d1e3e06621a9c353087a10e453c4123836e223c0f4889a821f043c09144f59a06374c0928ca288e302b40548bda88af224c44d81f10fd90306105820901823ca2214c1e910810fb60bb91d485ff0bfc90643e18416045c104436d8bba13d213bc277040d0d961b5836d0b760d921efc1f124a1021604288e487bb02643a486a286bb3a0c012410f86ba043a1b8c3f506e10f5604c837084eb067c13a43cf804a026455743bf8a2236dc1818dbc81a73e5c845409f81a6026c04f82f687731cd47bd827486cb055423842d183ae0b440ec435d824e04a4641404b8096009213ac41703ad09ce13988f704ea231a1a9cba914fd0d0e0b98466866b336c0528c6086372fc40528c8685af0d744c642cf80122432142cf0f0e6a26b40eb40bd83b21cd40eb85c70b86105c05d80bc85030c3c1848db284c30abc158822884bb0f6451d42298daa232456a4227887a223204cc0990eb506e613588c0830b081c3d2820904ee0d943b741438b7217042e3845681f33a5455c80f8821b1d0479840178952005a027c4b50966363a00bc01701aa013a062c0a51e5d013e58a8016804f035407e4017802e0394013818320c1009e02784f71f0a009c00b82b3018a3d1405d84f90f461cec46681a50b82130c19d81cf05221f1c134853d04ba0c640c58ba30a52039407880c7094a06d41ba84ef07720ff407a83bf138a098482b835f021a050c0c281b9044e08a40f2899e8453411c37381e50da6269c4588f6b1331089e50f8a2711ae25ec1ef8a088373213412381b911a628843b28a14837305dc150851b1426282c167897c830b061442b8801110a21fc0cdc5e702d10616123885310b22acc42886310fe5050e11481ed1fde26f41239242821b2f048a8831a802f013c27b8521018a009c02784a51f0a13dc27c82851d5e04340a183bf002e3c4420983cb0692061414f874f0b290616158878720ae089c1ca8b1a802f0ff406384a509ee13e40e7806f03362a5419d8b7b045e07041ba87eb002e08bc81481c106ea06141218b311c82) (q (ReplayFast.packedGroup 6 0x27fc4de88e5087a46242bc410b8bd642b419d84a50e9e166c76a81cb0a462932057c59910e602bc3b089f8815f21cc03f8f210bbe212c0bb80af12de042c0e089ab055a14b44ff85eb1d6627cc252874f09b243943d182010b360ec4134829113ee46d44eb410b90e601fc79085df109605dc0578a990566042c4ff85eb01a23acc4658b3f0e9e405c2e887a323f214a487283630442146410f81690ae227da085c84b02ee02bc790857f0a3619bc47288cb168a10f47d986e90e2632fc2d483630f5e47e2057cf2110e62a644258375015e02a485689ff137a139c15685d50dee19bc47288cb021627dc5518ff6855b1664790887315320e7c273807f135609c44eb854f01be1e8c2a182ad06ea1bdc3ba85b7099a0ca43fb42ad873e166427389f91e4226ac2a780df0f4609c44eb857f055a01fa2a7c39f0b323c844d5827113ae070442584e713f205dc2bf89bd10e62a644b7807f03aa23d43d182ad8b9a2d140898f6683ab27e429685d908960ab41ba86f7206e3fe458f89f70e32159c32e81d50df1139e3b08872873f21cc27388730b322a6479082470a9e16fc433827f0a360e7c3c28fa50cee19d43d1885f0e3a1c4c1d585c51e66471c1ba83fd0fd23c622e2c3ab1e4210f482b87f5108609c433788348b7f153c123817900fe21cc85680d106ea1fd4252827d21ca3ccc3d1843904020ec442f454f848e05e403f887303ca153c4c590ad01a20dd445284a504fa439479987a3087208041d889828a9f079412385e70a360e7c3c28fa50cee19e43d189830e3a1bbc28d88730b7e0ff47f189550a5a153a2dfd11514be22941ba90372259166625488728aef090441a435d83160d722a8c41d0e79139e3b0922c899b129424644c3a43a1b5c52144bb8976177c2f089f8897729142f389fc87c727e41c489fa8647139c7b7430782f61d92029c053060e0f8c6978d4b09220b7c344861317ea014c183832280a7014c6a283e31a5e0c3c5fa43238c8a33d2183c3e31a5e00b45fa4053864633d402983e31a5e2fd4261830715fa0c0c699849d07de12ac011855b0aa2071c09c84cd0b8612ec3c7836112ae193c28b82f5033a0eda266c307095615843928d2715fa13342bd8f310451154624e8149099a15ec4f289071f263caa029c3e31a5e352c5fa80410986124402980a50f56322a261ccf919ea0f8c6978bf5005a352c24881b703a6108c69982850986322c02c9135014a1542261cd4b17ea0f8c6978307092233d42118d33093a12ac2b08f0b1a962fd41f18d2f092233d42118d33093a0c1c0e68d270e4a04e43c982d688470c0c46743e397ea0c8c19f8c8b00520ce469c8cf5008206dc1f143239a820c1c19180fc8723430c7e04323883a107c7e087b721850c1e00b8d49064635041838bf50986322c05281b71a9613bc5b683471a4e0e443878cf9038e1d543ae439197ea352c2618c8b014a13bc0db8b6d1a4e0c8c81b8ed5068e350430b864d03ee0adc1c8842308ba35141dd8d1516e612a4123887e88470c1c1918d4109862fd464580a509de185c358860b00520e3c1a691908723352c27781b70c3e1c2426486170d622fd42618c8b014a108c21b838f069a3b4467a8b4119f10c8e1838bf50986322c0528029036e352c2778339072a0e646a48d390e8e2db402d84b3217633d469386150c2e187c5a0868b0c9a1c2467c832303ee13240e384370cd90c1e5fa84c31916029401481b71a9634cc1c88307061235046a28339077634e46a48d4321763cbc212861505ce1f8a1c8cbf51a66010c2618c8b014a00a40db83911a820ce469c80550a6b433c85d439197ea34cc02184c31916029401481b71a9613bc6a480550c1a1acc30c8703072242f421e84c889872fd400b833f1a8202b46a484c30776351459083110f21130e00b833f206e3b546a48bf51a8202b42618d39036e352c6a1842d084a2204409858b039a349a261c33d002d115e21386fe803300643e644019952049468542978b5e0d8a132c66907f5098647588708477251c8d48814841b10f45c3415f96d60dca048cd310f3612aa01acfbd039a416c01a405f861e124401040358106024402f81c902be00d40ae81d682bf024402f81c902aa075a01ac09100be00d437d800702d6033c20b40f38422087c1ed40918122072400b84a5067a0cfc1e687e9206e057a048c091017607240e68f0d002e018c252833f09b6081a048c3c9002d017e02f81cd012203cc1e5841f04c2008c3494091817607240e680351e1a018c10682070106080a031c265108a15dc74a405f8392073402f8063047600d455180cf0122019437d875709550246551829704c201f41a084ab1eae12745e38090852f3d14349423b867a08ec34983cd04c3167407780d28477181c11d40638116017c4398f4f136a2edc0e481cd000e01bc06384a71e1a247c14b8063067a0f341e18260852f3f3479a872a80c7220c06982d7140e090403085a3087a0e0c4ef80db2449018646a83df0fe5017e045800700c6017c03089c480c707240e6803508020cec1e5859d01a60b5c14b841f00c510060e6841d083e0f2c7448fc107ea430a14bc60701d109865878193098604ce29a85170495018e51186930a36375a003c5bf00c642142e28599000e04cc15882b5055e034c1308229052d09860378063156a) (ReplayFast.packedGroup 6 0x123c17086850dbe40bc367867f0bfe10545cd844f08960fac5dc8b491552152c187840687d701a45c485cb1551099e0588019089e112c1f5826708d20ce45cd902f0db61b2c1dd8b990816152c5a1446987d602c400c8469172e40ec35c86dd205e2e6a234c33904cf0064058846907d62dbc058806f003211442278b790b0a40bc36f8705212a2c7426387ed04ce0c9c1d58a54898f131c19384fb8756190a263c06b09821134227844b1eb6298c53a8f3d1ff911a65ba903516f10fae00c80b108a20c8435086df205e2de422883210d421b7c81786052076123c5d783c315ee00bc03d8b611fea1144190868b0dfe1a9432584b3036a071c79784c7164a07a4239431f88a2113c8c9415980b6114422686af09f502c60588b7f06722e7c02d80b116fe0064228844d063e1a8430286df20762ecc1e18afb09f62f12058c019092600c40ac8bbf082a2e7c0588b8d07d62ab45d9830f1df502c600c844f08960c0486880b087d71144226849d06b62ab417a830f05ef0eac51541598032124c2b08b8d0b7e2ecc0348415173d01a61f5835b05ee190c034846902b116fe00c903b0c0a1a142fe4561803217f433f85ff0b962ab22adc00105d513ee226844b204113b6226844b0d5217f2244c05b20823adc0cb44158b8a41021f7c4150be61db200ccbcf156212241f78ba106722e0c00c84ed15b602948908b1289db0fbc27d8ba087df12240db83ef17060cfc56d867d00b61a9430f819715610fbe00c867d0d1619fc1aa8ab0803312242288ab100322e0c19f833915b62e84062c029004500662df8ab10912114416a8491005a0c3c5e18017036e00645d084b30cfa1a2c37f802315b62f2c2658f1116cd008e0db80c480331274255855b0ac20fbc011845108960d6c17984b905ea0064008848d07d610542768517126e063c1db45bf972216fc24485c915b60cfc5c18303156117265c885bf09121134227844b15620c0c1848b8317860ce41e483bb17962e840298bb5024a1f8c36c84408b7f16fc55842dd80620b722dfc451089e010c17585ff0cfe0d542e48adb0b7e12222e4c451089e010c17585ff0cfe1a3c34f848900520c845d082dd0b91172e228844f00860c0c17545c986722e0a2e2c68b0cfe44e22dfc33f1705168634d867c89f70cec2444143953213ea003c007028513b600384ec8b3f001c5834277800e09da0c2c00703091436003850c83b7001c0ed459b800e195225fc007097d12e600384b88a93001c2a44599800e2a322b8c0070d19114e003845282b3001c0ac4567800e1e922a8c0070f41153e003879e8a27001c2894501800e1e22250c0070df910ee00385d082d7001c0b543f3a04a0eac3bc43b9836e23fc40681e912610b16193859e8573004c00f875284eb004c13a42b5851e030a13ac01f04e90ace0e381be8423060c2a84189887a06220ffc5010ee103a600a81ff01d104160e286ba80c73ef46ee8063038e38441088fbd0072142c873813b1d1d018e6cb8ddd00c638447888cc51c86359c623804103a60414115822d1d1e36d2031cddd04d2018c108c2111b69018e2858e8f00c603b429c8fcd0a4d018e28590e71f7a00e43e0806285631ef4157c2af06120c0461942af9c1a0c3c61a4217842e345c5f182af1a3a02b469284f31a06348c15883c701f90ac6029859d0b0a222c2548fd50fd21cec81442af842e345c5f181b71a4a0cfc63e83391a4602940148d1b0966128485d80530c2a0f0434590931a3d097e1e08052842f2f8c16a821706060c3c68c8d21093a005c20f84aa842f349424887170d12184c016864519e5084e3da918f102d063e0ce83b882c7137c0858b7c82af10ec2b386750e2632fa09dc1a503462d62061c19d04be05741f940b586720dca003c00702c6055c2e44007816a001c09d90a5056a0ac4061413b858a073c0378ab5031d001e0ca80b50276001c2a7413b832a02d42b8806f156a04ec5718b3b04262caa09dc13b03a60abc570821716510abe09d82b3056a0abc15c821d12a608b456f4571816a153e0e782c4816b02d4580418f962e063c58c42c5856a0abc00b919a831f04ec15982b5055e08b400b89b4820b063c89a40b5800e425c05a82c502760acc15a82af1f7a071c00b89b50ae2153c082822d04822c5c54881d3014a2082082c13b16522c640828a928ae304ec55f8abc8adf23ec0fecadd0c9104160fe81048a9f04ec5a58b368a4707a489a452181160d2a26cc4d918e9139e0458ff489b3029467544cd9b42398c6b88e77172639b2155c2ab0a5a40b203dc1c50966016c35d8fc900f512ee056851e894312cc85d861f0e121cbc691446f848207ec11243ed8b4246121cfc48f08a9063e74e818e86d300b42b742bf83020afa156c2b700fd099e2f6857083ab103c237411b8236099a0d4c4e50351051e0bc83ec821712744bf40af838a2db2043c5251dd501fe1cf80af07fa16647908873153225bc425852113f205dc03f89ff0bd642b475983750e9e27cc52f86e70d4e2094043882706c5021e294852b0a5a1744250813a80ff21cc03f859915323c8405783fd109614844fc817712de12ec085857f055a232c33781c1135614b4332915d06ea075437b8347010e1c8c0a3831913ee2e043388f68855b146c2bc828922e20da2085c521097627e404588cb0216))) (q (q (ReplayFast.packedGroup 6 0xf342ab84ea80ab0044019cae7067e16d2002c451089a113c02a830100d20e8c1d08005006501a6228844f0d6e1814301868505d20bac23a800080ab015433f85ff0d6a172c80f806880ab1134227805507460e84002847905c101a655385cb150e0f2c00c40558d6e180c023c31f0b962a2a019c00b08f209341754011808e0044019817f008e01541cc8393002217ec228844f05e100ce02a804707320e4c00885fb08a211345018a5903e221aa008c03300221134225811300ea052c09284410db21b7c35a8685203e3c5c0dd8055171a01a45d9414b808e01540dd815915d20d6c207834480eb00cc008815902962bec78b80750cfd052e019801100621144226844f0896049422086d90dc61b7c2ff86290d0a44e423a90f705dd044e0ac8af7002200cc00c83bd175e407c30286851e2e2f1203ac5ff0b962a1a023c44d089601d451e804711d2114452b815900aa004401981bb06b6044c0928ae906062a1a089c055089a112c228807514ae0d6c008844d0896113c5318b890602104c5dc4075829613bc023815900aa00440198451089a113c225839511ce21b403a811303323c5c5d8867f08fa1ad41d08af1024a2eba0ccc14b00aa0e5427d411382b2044c019414b80aa06ec193839a82272bec0928bc4808f01540ea815900220b5488f834906b60a6419480470ea20fe2023c44d00aa0754225832710fa0e54538829906be056409e8269024200cc00880310032146402385b30b6216ac0a585a707fa15c408989ed082229cc2a687190e42199c386825506da07a43be84b503310756226844b08a2295c0ac8b3c837706ec008415982b22e5400c415980aa00641e283cb02b20bcc0ea835b099d075602a8019078a0f2c0ac82f307363dcc783417f83aa16e40bf42f3853217ec02a8451089e0e4c178ca5310d207c45004299889a113c2258643064e298a0acc0550532056417883270c850bc61cc8054853301541cc801907960f1402a8451089a112c1ca8a57076210d424e800682b31144226844f0896298c1cb8a4e826f00648748e8f08a21134227844b078a0f2c82b8ebb14c60e4c527405580220b541a540118032004402a83cd00660ce42da84dd024a0e3202ac0110066015400c83cd15da2e6c09281b7089a112c54f80a500f2419430d405580320f3402a8137150d015600c8451078205645d7901f0d721a7c1908bc480230154019834905321b7c3028b7909d611442258b7f06d22d4c54d80a500220e541cc886c80230064275801105e22da2008c2f3093a0d6c17a8011095614dc0c6855d038e12e414284a085e30c241788b768533183c34886a120822dbc2758b09063e2da4179803f05322a6a178c01907960ef4573901f16e905fe2db83f2826f06dc24440b3946e0e4c514405580aa02cc5738033026e124c5bc413788860154228844d05e205fc09b8115080d0bc602a844d08962cf451e40b38886015400c8451089a113c22580b3067210fc51e8a2d146e3a7c08a83310e9204dc1788b70887f02cc0bf8137022a11442268407872628aa059c03306720064226844f089602cc57b8aed078e0f048208af515e21a8430286cf0dbe0e84203843f09fa43e2059c33900320f042348125175e2e6c059901e8887015422184ea89270494234c451089a112c46d88df22162372221c44308be0f1c00c44438b6a006436683a8871b110c36c838c8887006435a901f07530f042454055803201541e684ea80ab00cc00c8055079a00cc228834906b6216c0528a9a80ab006402a83cd16d10e36226844b08810da6226844b0252162c2214267863e2c2202ac235153600a402184690d2a184c0528054846b0f3400c4033803200cc55b8235079a2b0a11ac235089e112c13384090da2184c11a8a8306d22aea133c267046902e628180b9075108d6568801900660f2c55b403395ae08d456180330032113c225871f0cfe1a1435a86cf203e2b341de8ad1081208d45618267861e2a0a11ac01907822b3480f86b90d3e08d4564867d15ad08d619c84d281631134225803309221b1a00cc0b109262b4c058849315ae099c11a8019071a0ce4564449384ce0cfc11a446988a2113c59c43eb8cfa2dba133c55b04ce00b426380350ab6099c01684c7046a0064226844b08d2124c1f584ed0d161ad481d833b09aa3afc5cf8bc50d0a12dc36f8b27088204843a244938ab6099c016801909261f4a234c01915ee11a457d455b846a02c42ad801884cf08d4058801904ce156e5618b7f16f20e342abc33b16dd099e2ad856104ce00d457b4267978a08d401982670aad158600c8561006611a455645618ab600d4543455b81622a0a2abc33b173511a6249846889db0c0c2e58ecf0f4d135600c849305c21a1436f823504ce40bc5d78b9b171201a45dc44c78032124c0588ad715a611a632f902e882b00b40198a8688171144227844b0602102436486cf0bfe1a142ad43eb889e112c2ab830f21a1099e870867c846b006426280b109a6137411a84eb205e1b7c3428ebf006a16d211ac0b109a613742628019067a0e3424c40b1816200642628267091613742c284ed09d608d41e185b4846b161427684eb08961d2c36f8705212a13541118ff5038e08d2133d03509b902c600c80b1091e099c0188aff05c21a1436f902f175e099c00c80b10062) (ReplayFast.packedGroup 6 0x16143238425143629d437f8a79048e43943f1405d80ae043401283c900ba0ce41cc8395094a1fac28c8bd9079212a427781b7014a028c6448c85190203842c28647084a31fc37f8a791482296c53a87e306a20dda02ec0ad0c61015e1e48057078e014a02bc10d0056009425283c707762f640a587eb03320cfc1cc81b7014a33bc6718cd51926038405b804119a2125c02e8c9f00ae0484093853f038e330202bc041084a02dc01580cb0c46189c312863b0d161f8c36e860b029a437c22085a500ad0666012810d078e052c1a380ad1bf23fd40e6821d1c5d052e19e83390975043625483c9004a0f1c086833f067a0eec0a58bd903c216140cc81bb17d5078681b842d095231b46328c5b028610942fb810f224d066683a84a9079200941e3810d067e0cf41dd814b0b0a2f64277819918ba06ee25481430bee043c16341998c8e1bfc35a84ff169a0884612414ba06e10b45f98c7918c6316463581b7028613fc21285f90bee2d3489386b9069a0dbc34f86370da6303c0458744821b0f1c1e4810d17e631e41108c2e821b0f1c01283c909de04340a583bb18da2fb41108c2882970f240a58053036e02a43238beb0dfe0ce434583a717d1052e092802f016e3fd40da8199029606ce2de8615160506660da802f024a1614247822304421f3c60f81c71809052e62d80a906723192086c3c917a22f7c1108bd2804b0f1c25284a907762f640a58113004a06cc086851b18f104360cc9037004a0eec0a58bd9095212942c2858b188604340a181bb0bf22dca0ddc4a90792044c5ec81e08333129425483bb17b20f2408981e6804b2f64254814b02260b541fe8867110e00941ba83170d321bb43008198804b2f6425483bb0296044c443886705aa0ff4252810d02860d1c2fc8859004a0b1c7d186008297052c7fa416b8fd6027604e878a8297052c1e38bd907760f2425484a502d61614029841d03ee3e140dd41f7878e2f641dd83c9094a079e19f83390fd6078604e81e10f1506ee81b81bb03ab136c81441bb805606d40778dff1aba04340e38b73059602dc0208cb31b1202740ff416b82d610748a781b3844e2214400843710fe15d4895416b89de05ac28d88570dca0ecc915416b80a635dc0fb8651109d052e1e38bd907760f24254888d0eb205ac7fa8199036a0adc0a582471baa356c6fe8d13038e073402080b70056361c3e88cb083333e1442c416b878e2f64254888d10ce0eec1e484a509de06dc086881b09921d8438488870ca607dc15b8247029645541ba82c702c700941a3414b84d225944c6410f8826058a012c32b004904360db833f067a050c3f585f7013a1e2c0458656813b08344408439110d00961dd84a509520f1c0878eb10bd617e426f90370fd20ff401e8ff5068e3fe40e78329091a145c012801b017e0814086829e804b1fa43a6825904d23ac42f585f90ece137c103802501320f54147809d009205ac0b6819924d20cd40e0814b01a10666277902902b20d4c91d871a82b335646578e0716823612087c10f2066104c04f410f9d6217ac2fc876709be40dc3f483c905aa0ff425484a5007a0d1c3a6875d0366071c08b896507aa0b94087808502963c7427a80ef1005043e914810f038208bc45a83131f4218020a5c1c120520e14117413797ca0c045f340d186a6034411741138bee0e640a140d196621b52059c3950891021e1ef81e680ab01542c8808680ab01542c98591002e1542058ca0d23f2284202ac0b10a1602cc2c9859100321ce402a82090a8203443ba8339038e2932068cf85053502e62008df481670a447fa40b18b2616442928550800300041554075800215aa034c0010df101562c985910875006600c80d11e15011e06a8f36803303447de81e0802303540f0400d8bd215b2005c2130f6a0e141c38946800b074c30440038a9e1232000c01900021274001800b078e157c27584ab00d20032001c005000600445dc4033893a1f5c1a24011800a000c5df80050006117c2488011036e0cec5cc867d09661a2c37f84cb1e222d72006c4f9000212740088451089a112c19d83991d661fac52b400385aa000400c849d0abe005c255400180020044242833f16d22e34788800316aa2ba45c4858b0161002e002801108be0cfc5bb4005800a031c1fe80fc800b00440028033000a006411a83c509d62dd403a86a10c0a02e409b8b2e800b006400283c5150e0c3c005800508a2113417b800115d216d41ad8aed15f616841aa400b8b6a1144227844b016500160018af1082a2a1c187844f08961024226844f0d921b3c35a8685074211e416f4003806a0042000c00d000a000403a800b0d390006008800506760004023868f0d3e000c1808bbf0cfa2e62001c5ff0cfe0154347869f08a211340018477063901565cf849105b10016000800d09d6117c26284910815000600c83bd000200340028b7506062a82000c00500d20154008800106762e5a000c00500d200345ba8bb308a2113c248867d00061a2c175867f000101d6008833b07d62dfa034c3bd0031015600c8005077a122a006c0050032004419f83a88017180c1334005800a002c35b8603063e2c24008833f00161ae434f801109ba114419e84c521be1262005c00500220064228844d089e407c1d183a1001a002c23e847b05de1a3c34f832500aa)) (q (ReplayFast.packedGroup 6 0x2b40128e031c0213cc0938e050b0a3c442ce888a824f008c701833f1be60cf46f684f31c0206dc7888035078237440538dfb0b16049c21284c90dc211120cbc0eb02b1008e0db8e03195a06bc5ee8ff51bbe355c020802500520a1c89081971be60c0c6c18de703660d341ad80231bd906ce0a48de7093a056c2cd8df3068a0fbc1cd41af995a2f740cb8d83038e37440d78079025238020d7c0290c2e182c84c8d5683330ed479d4197805241e430a8ea111f6355a0c3c2c5073505ae0e38fbc82cf12040ad416381ce104c7db415b804a12aa085ce2d0b0a38aa075c36b0d46042c075809882b334c47b784aa812f025c3e14153824a00bc5814143805e04940d940af86120bb2053c0af18f634440538d0b036e050c68983391a12016c2598be1032e185430f868b0e12424c397825f1a19050e6828d13092202bc1a48c7b036e2f840528143059e47b20a1cbe11a0a029c6858303061e341c687849d06b6005c1a28411095502be0a180af1a0a344468980a71a1606dc19d8d0902a612cc68284911d4a132c2c28d030242014a0a9c7070d0e2e2c38f4143815e34146888d131a1e029c685833b1a1212cc0db8be1061e45942c58f111a0502be053833f1a15029e0a98d05014e31ec057833d1a1102be0a98d05015e1f94687814306222f820a1c1531a0a02bc68683c100a63444689858506ea1f940128d0f08ba050c1a6834f1a0e12741a284ab07e241342cf8a468287054c68280af1a1a0f040298d111a26050c35887010195050e0a98d051a2202bc3f28d0f08ba0e2c68940af9a22054c68280af00a60f1c687845d084a0e7418c83751a2600940a1849d095641345328f15085d050e6888d0f08ba0c641ba8d070f760c141b28f9d147902be6888425073a0c6428c83d31a26161405787eb004a12ac006841b151102be0538c7b02a6341424a8143030e33c2053cbe1014e344c2798d11015e056c27980a702b234440578d03036e0dd4014848f0b0a0f9467b84c100d6071c0d788171db6206a0adcd0300a604840128d0f0622218a0acc06f06ea0d1a0a9cbe11a260c34056912119e1052e24e811282870cf468882c91a1104de2408c0c8243157c08980250a923d5a089c0252105043e1c191a08007156425c8002821b3fb47e040ef9cee161c73c40e1879241ca068c1811fb1032e0db87da816705d485a405d8be202cc19f833d0e720f040858aab09460172059c54f0a12137c1ac40498e72137c79580490ee502ae0d08b58804b009405580b1806a03f2055c4a90166050c2f587e90162009459080ab1f0a1294065832d091a3c3477440cb8ed2445c39d809d20523802059c0b10672005a058c025164202ac252802701fa2e541a384f9016231546698017014a0f0c73287e702d502c601280ab01fa0d1c27c8b95004e2c847c284a5095202c46738ce9002e0f0c3f387eb19ca32b467083530b0a10941238a1a81630e5401281b701561294277805b016231cc638848f002e12cc76583c318de1bfc2138c66816306dc0528029032e185c3058051007e0be472a40ab804a009c00b80ab0e9e17ac05883cd0b2902ae0128f85002e2c8425284a9016602ac1ba833f09f213dc19c839500ba0bd43a3850d090e0ec47e580fd1e1a2cfc74a88bf053e08a403f80cb1ba6077c04e40cb81a2160481440ab894a02cc05582f505fa005c01287e907ee0f0c07e40ab804a1294055820102ce0ccc194873f1eee1122059c0250162005c1e18461015502c601280fc8157009459084a91f0a009454c80570572027c1d787c31d59015e03f805707fe1014058887b03ca264a02ec15b02a60584059845280af015c201924080af02c443b81e5131d01362888281077d010e5f78137061e0c246944025802e00941ca8043067a043a021c025072a058a012c02509de010c02b833f067203841dd83c9078e01340db805d190e0c6c69b805300520e7a02ec1b7005601747f78ced1aea39a429a884e80bb01741108dee80bb123c0158221036e32bc7488454809b2fc45ed8c5718ee31a4600804d18a5015e01283c900ae0f1c1dd84a5067a1fac5ec84a900ba34f473c82211be9028e0e48ff480bb0cf40db811302860dec16391270bf2022c0e6808516a203bc1108e3480af00941a390370fd212a425283bb007a0f1c02b8f3b1da201ac28b82030f8d015e19a84ef02b23e140ea4043804a015c1e48c751a8e06dc015805d067e0ce46758e6700b601dc30b860b00a200fc0218f2b1cc1017601284a9022639dc7c284a51c0e136c3e4405798ea1364056833f1ced0096012833f12a2015c01283bb0146017428c8bd909ce0cf419f8ff5036a3e1425484a50e8a073426684db010a1f246ea40a3804a0cf419f810e80bb009419f8951004a015c02e85850a322f64163833f079214641108f112451009602e8057004a028c11092688147015c02e810d004a0eec0518221014a32aa051c02500ae01741cc84a507760ce43f5839506ea14645ec82d50952028c7c2830703da0d4c426852b0442146c740878314c1028e02e80b700ae13fc0868399094a0eec19c87eb005614645ec84a9074a1af431480a306a6032c28d841314ce29b2051c02b214101761dd80570a322f640868025079212a425284ef00ba0cfc19e87eb036e02b405581431a7634fc69a85f90bee) (ReplayFast.packedGroup 6 0x14b429589bf207e28e202dc25b06c61c8c1ba86ef1fd204ac51f404982ee14640f4838906c614b429580491f263f9c4dd4049930240fc4aa402d946229244328f930365002608983bd004a16242af8167078e0ff428c834d07360d2c1a0831900ca04dc004802d149221940c38a44805b0d347e0839b036e22f4016804902ee0a5c1ab402d917a290c430805b22d618aa004c55f004a162408983bd078e0d341cd834102ce0d2c0328337026e415c18c8fc1036e397c1fe8519005a0174046800907f609940b080891f2208ea046c08f012602543a1882a8013146401283bd078e0d341cd83410632157c2c4811302ce0d2c032813707fa06dc7e0802d00ba023402d80090a9a1c8c36286ad1efe3db4534408d939e20e44e385dd029e18aa02dc52d0552016c488405d8bbe012415085af06ad01260db805d06c601240b9800b0a421ffa02ec52d0e82201c02dc08904c901262ef854d06c61c8c0a284d6805b00b40248889103220f42f18521011220041328343011a21ea024c1870016275404485a504ca29ba016ca7b110a27444a48995011209945354009804a157c53e88330a923eba001c05b078e0024613802d00ba016c0a58347185e13cc93481b517a60f340538c2d024a01e430b86b100461174182838f18460d3424e81af0aba4134001804910dd017602d8009184e052c19e83c70116008c61683c1060a308c24e81af0fd60174826852503d900b602d80a3067a00b2051c05b079a029c0048c2702962f4c9348c2d024a1fd44b28121004644a43c8405b816e002602d80a3001230ba02dc339185a016c612414b9fea30bc0db8025001613cc61380a30011050e0db84f3001500260048348816f0d2c051cc21185e02867888035183e2e2c0db871f0d061c0c616858b226e2ffc61284f30676309a02dc33f17a60f3405383c1185206dc02d4009867230842488bd3185a44e4344861f016e06dc0a18841001201e45fb83391842124401291390d061c0c33f863b016e028c0a580a1142d052e0db855f022612540c881e9099215fc0dd414397a604a40928c1f02d6029a05bc33b17a600c42488c050ade2fda051cc2f18420b7433f8ea117ee23ec602863b0146052c61190c503a201fc25e905a814717fc01180a118460bb47c18c2881430d6c050402d984a30b401683c9077608e40538c290d7a1ae421280b70c521a7c5828c0501462f4c01790f480b702dc0a1402d984a30b461784b3005a016c0db833f0d4a1a2c5e9861f0dfe1cbc61883cd02a6029a02dcc25185e12cc61681b7005a0cfc5e9805b212630a41e083c31862029c397802f024a41ea016cc2f004630b461384f308ba009401e802d14860434236423987920f1c1dd80a7186211fc614423585221672107cf3d0ac507961488728834f14bc24b83e8833f3c342cc41998bea18e20acc15910c9028624e819881373af421940978142159a043c41f010e1ccc04d8096810f139458784e906cd01860438060830f13442f18356810f021c57c41159d0a25a40f288468143081c0508276816706dc00540ab9fca067c055401384860904444910510a9002e00589470582466c08a894d002603c449e80b3080624c2059c013029207740b082390016251c1608925102e05d47f385c10a523f947f98115129a091c066894f0102096486a91e30165045679380139226002c4a382c1124a090400589470582466c08a830b0016251c1608925029208445e38013003e253c3d68727032a069c3398945123104560058081128d002e0c3830b0032253c22d8235102e002c0bb8115124a1ea4769894d0b72199439d8912822b04541238241129a3c9c489418788b608d41078925030e2534793800b101e244a0c3c1871249083e11a91051da6253410785ef129e15e4375871d126209b4209893d0a364172136c0231dca090c4894235846a441414c4235924a0a6408a8f270482244a0c3c247022b116c15b8295022a0c2c21c843d1286253c14e829b1262061c2e6823504da45544a6429d856e466a08ac019129e10dc4a1919b08b604540c3c29b126224f404f81871ec63794173893885370dd47b1837c853348044a6429588b6002c799825904fe00644a7414182820bfa11ac41104690a1e1d58a8085030ffc18941638a5602ca008c0810022022c0db8922822b04540b1427b86b60d22133c6930045097e13a8fbc84b309f413d830a8283014c0a040e9803e03a20bfc40f02fd03e628980f884ab06f43e741ed813a07b41c3826082330dd47e0832702323e1c1ee82e30681093640c8243100d08d629b853a845f0a7400c829a844f20e41c1883a842715dc425420d841a091c453420d92a6090c4bd42059496219c0f4898a840717a42c8832e840306dc33141ff8be6140431c409981320e6a0fec28b052a22da0fbc59b0ac5028627084df0141079e5de8de2801b149400641e19eae056a0efc1b70a7905f62b4863302f9075628d85528377397c29340b587360cac1b94099813202d20d9c1e9131106be24e815a832f039489e4159a0622922093c865149207c44fe40ad828e036c4694053843e0874029402d832e0c8c0ac84e306ce2c3a011cc2b015a377c6ab80411c062e140118127039200b2093cf0b004500b64ec8e031b062a940568ddf092200b40db81fd08e502b6011833f1be6)))) (q (q (ReplayFast.packedGroup 6 0x9c490d8a4b0cee19cc00c86610cce1e6411886bf049e02fc8d28195050a36a205bc01d00d30adc0938247241226bc15680c101de030c433827f00d20ad405b879910be055c8fd4069856e049c060813f055a26bc07780c310ce20d42968069037644fc147879902e203341fe83d28187413c148857302a205740618fab153a165a077c2b7024e030441a824724120ab442180ef04d607ec00c879923f604240f98f9301be2f1c42e839b1f820edc6d540c1856e26bc05582ac80d3035c06382b7135e0ab40e080c1024207c42b285c3106a1d4c05d8145056e049c29681f1241226bc15682a723f619dc339865900d2044c26888431fc2216a090c2b701ae031c4d782ad018207c409080bb2032105c0ce81d6824320d415b81c1135e0ab409081458fea006415a80ee8243482415b8127135e0ab40b891fb0cee19640898843016e079442f893b10cd044e13e846e81830adc0e08127018e26bc1568863137e05d408980c1003a486c068867703f61964112411390c6035c15b89af055a02fc05d901911c2105c7d440c184d209ac06189e6817f07c413789bf24120adc156813f23f6007433b80d10412081c33086bf0906121c00d80bf1f2628e417c83fa803b0adc00e8799018226bc04382ac82170eb4075c2cd1471007615682b7135e0a3c00e40c1a4120adc09382ad135e067414281f102ea091c8fd86770cea19843898fe5137e03ac52586350ae60a442dd81e50182165a075c52d048e146c066825307fa28fc05b81f903ea401451c40d193ae07c44f340ab831602aa02dcf8501d6016c7c983b880b703ac76985ef0ba6416c13482c115e60a2c02d80d1038e3c3a077c83510ca210c138886681a34414102810b022618b40b9843d02b205f428d8271018e1d7c37a83fd0152034441a405b80b6290a075ced30bde0b0482d91051f8203ac579828b01de081408581130c5a290c43081e91309044e3fa88e103d22292085c9e7108607a44b140ef9f822bcc2f7828b0226174c0c081d10de23a4c0fe892d02e603bc23386eb0dce1984353810b10ce292c4e18a3313d6442412182310d7e4692085c1730cca26fc4d48ae5106903be1fe873c81d70b047e08ed30bde060488281b7077224bc406893512661bc40bb890f0f8a199206cc3750fb902be24190d281070a443cb405d85ba1c5c5e940338066018c1e480af00ba042c02e83cd010502be02e83cd010638ba02ec3cd00ba30e46e78e291c5e38b46b180410a96123c1e18e2709fe147438a8611006a32e4081850e80bb0f3402e8e790b3a00d428f8cdf02520354401405d80ba087c011405d879a167401d83c300ba0094057813901aa04540ef40af806a087c934888c80bb151c2a581af02ce309c6f88de500ba001c12e408386fe03ba019c063079200ec1e180d518360f340678f0d015e020c0d7849d0066151c7938b0f1016238c07582071d2a17d42f4833d0492095c27e82a5036a036409081451cf2147c04e4145828a39dc66d8d9f096a00a419a87fa828b02740528cdd19321614247871121e1036673a8e711ce6336431e8d9c810700ec1e483c301aa0f340578aa3019e306c012804b01b239c40a28e950f8e121c72f80a303320a9404e8083222d0516793812b826e056a06cc3c91546033c01d804b0786118460d80250256303479382bf03520362095c3c9079a2a8c067803b00960f0c23080d5015e306c01282071d2a1f1c12b84870256397c0518199054a020c090412b828a052c72b818d1e220a440958cca829700941ec818d04be0a2c43c41459cd60634788829119ae04ae052809c815f051409980af184e017409540af815e2ff46b98d4d1ad635bc2a5830905b502be0578e6f042a3702057c14b0a96085460c8dbb0612103434080ae829731941ed81651cb104ce0d780330eee2c3c0758329026505160118e75042a370a095cd55004637c46d587951bc904866138c6318ca318462e8bd71816152c31f41198d2604fc54040639bba311c72181191ace01040318e11039a071c6628efd1b2e029447d916900a1018e10f821d1c8a018c69541199e160d2a08ac229031e0b5a089c9e91489043e08a8961085204544ef40b7833a15f2051c5e9041d02560b381ac811f04640f6408d85860762044c0090161019e1b0835880cb019400480fc80cb00940328d3102ce035c00481bb12e23034067875304cd0196004855920aa15642ae803500ca12e45ca406580ca1574004824b0a0e142c06a8ed31e1a1e32032c0350092073a02ec31106123792024c4a70aba002425f87d4805b27ec1c0884a801310742af8025005a00240248a22805b0ef4012855f1a62059c1e38f9303ba0e6c0ae806706820cdc75581ba80130ef401285890092002426788788013012402e85df07fa157c0128589078e044c698849b079600240168e5f0a3214ac82e82a10e461bbc293801900c2051c1e8810f10a90176004802500ca21b47c9805c80cb00240db80250abe397c1e380651f261cd41cd8a5d126e0d2c0f881cb20b62812032c02500bb220c024c12120b500b60168049148628b402dc86103d23e4c4c24049836e1464024880d10b63e4c03f82930fea05cc02d825b06c61c8c1ba86ef1fd204ac42f405b8a5a14ac41a903f10b901260db851902ee0124517800b1f2601fc14988e100b6) (q (ReplayFast.packedGroup 6 0x8ba06ac223014d0346053800318623c441118004815f3c5c34187030d0a1c2c24880d1000a071c7de80a70436304412b81ab1f2602ba068c49d020a161c23e84ad0a3a12342a38e5e8187000c6184059980a30845e98059096a06f478b8bb1158219fc750852280370ce46124015802a006a05fc0bb101502d613c86f4812f025c0c2409586ea0432046c7b30169002e0db80250016030c1608ed3220a16e404680bf0402469c39d800f080a0344011408d81860254046802501862eec28281b700164414100800907fa3b4c2dc905b00ce1cec16091a704d206dc06885531c16445439184f306161bbc8e6828d1d521cb42c18807026a2022068c1b701a102561fe80c3220a2eec82d82c1036e00940058095051a0af418580bf0402469c282911501a3093412181e911f102560618bbb20b6025406a82a2812b030c88281490f6e077404a40c3804a05240e1919a818300740ad40bf9f7a05240f7401f8012009400f8aa30e8602b6241815a803f002407e83c5003e2a0404f806880ff036c0a3807f015901b60c08f3901ee01b437d40b781a6146c51140af967e2a12055c1e31bf236ac10d80a681470c9c08e409d86ea0e42019cfc1073600cc16a80688127065c057408f880a003a043c51b0e461cc41f68cbe810b476c007407f82ea1ff203bc10f01a6288c13889b480d3047c00740678402146c28240298d2608fc0114005805200246218005042e088460f4005800a00a40d78c35004a397c0048c43183e2fe41e4803518662f54033814d0c821a1c2fe4067845608b474a8c12805300140128c3d01fa00a462189ef001e0f34157402981fa30f40028c1f0a96085460980bb00720094698875320b6288a002c41f01fa107c00784a7000a3ef401a802918860f141e6855d0ab2073c158806703ed00a620f8c3d094e04e460f8bf9004a1464587819300d217cc82981ff0f3a14cc0d089b507c200a2034c00f000a0e6c7c98883042a0ffc60988791e4e0462014c22d182500160078005182630e460f802517f208b40348f4f120200a2034c1af037e26e41e383c9028100160028c3909e63102002c005183e00d40128fbd0072073c0818013107604ec8738487181900166208c39187e01a46198077036e13cc61d807f067a30dc212802500162fe40e48005180d01de0348c3300ee085a03fcf3f027a040c01287fe80ef307c1e08221188501a66208c3905aa1cdc1a581b709e62eb43d58c0680b73b747d84051870a003a016c1b7232900a61138385070e273a00ec01d02f606040a8816d176e0b54063803b01ea0f3458781930786033c0518a810862007c1ba833901320b947938029005a01443a9888280a3176c23286eb0dd21a5c77a805b00a21fd414087f880b701444c682bb10be0a0443a4051801e029418a403f851205a2016c09d014a09840168c29186230bc61281f10b0a109450d4029803a03d41e6803b003e2edc58780cf06ea028c0bd8181005100b6130875b03e21b52014c0c70ea6220c06985a300c1007e00e80f5079a0f0c540803b0146033c58780c702f606040aa8bb705aa00cc06c8085011e0dc435183cf06520b9419e849d007e1f5479381330ba607e47de81b50ea611c4014801f195e33941888212805331d461689b509e6004a00fc18102da00a4028860d0c3201dc03c8107025a18bc77a86c10cb21ba411282130622118c32d401d803a2edc00f839b067220dc1e483cd07860fd4540805b02bd007e00f803b106d007e5db841f0036007c2e385bb01c203f200fc02d01f9006e00f801b01f5007600e80bb00762edc20f83cd07862c3c540802d0132016e24e819e805b00ec16a80331f8203fc07183ce803b007420f8fd9005a04fc1e9402d9fb22a7200ec41f1eed003e012805b005a049c00e80871356212c4d7807f038201a44fc83e302ee003c1fe866514be27fc37580c30cc2275c35f841313e9003e00e805b109601a41f189f9005a021c0e08127135601fc01191f90a86003c4eb820903f636ac7c9839a801f007402d802d024e01a44fc80870382008c8fc80e710960f8c4d7807f033a030c14283af0ec6003c5a2406980b626bc03f82111d263c1a016c05b00fe26bc0d0801d1f2627cc0168087135601a404980c701ae063c4eb901903f603543cc81b9176e27e41cd85e30c5a05a46d789ff13ee080c48e409380b601fc4d7801d0126275c0ce82fa8127016c055879900fe26bc0d0824b0a6600747c989f3010e26ac425806901262d1c4ff4093821205bc26880930bae15a4572854513f21ec44fa40ab80b601fc4d7827503162fea043c05b015601fa034c01d00b627ea00ec2b7135e0ab40348087003a02fc4318069056e0ab4421826b016e0a147f288350426487433b86610d7e0b3442e40b7803a210c15b8195018220d410980b7017f05e40b8886101021fd205bc2b703f609ac00e8863017e487443386730032199c1278798803b01a415b817503e2007406880b7032a3c9c13582b7137e09040fd80bf149600643cc824f0cce19cc5e384c2817f07ec120826b04a241a205bc2b7003a03440f8817500d20ab41428f0f1fca28bc4df8093048202dc47080191496418c07540b7937e07ec084810a80d30adc1568069015702ac4d7406980d207c40ba82b7024e091c15681d1137e02dc068826b03f6) (ReplayFast.packedGroup 6 0xcc4d34067977625ec02c803b83e200ea02dc057007600cc4be81f1005d015e04780331776015c073896d0076416c1348ed30b6e16e40c0802f1d521b9c333805b12be03941bc80ed03f23b8c4cd90030e7e03da02dc459001d015e5dd8033036e242a01dc033106200ec0db8971100900ee417804f0bba2084123803b0fde47ec33c86ef1046010620287b8807700cc00c8830806700cc01d81b7100900ee019882f0076208428d82471f4a20a411987ef23b6208a01dc04f15e61fbc073881f005300a43164033806600ec02b8af30081015e01d805903e225ea020c1b7121100f60db88fc807700cc01d80b315e600ec2bf806300a2040c598800e807700f4375871d007500f60478ea88077023c01985d90afe00ec05b803b0a9a14b429580a101e2022201dcaf3001500ce0bb85d9006622c401b83890076030c4528405208a1bac38e851b16ae03fc45485290b5214b4450803d01da10dc45583ab0fc2062c051403d8dd21c4c2ec876b0b1900ee1ef8036806710f40bb85d9006600ec05980590a36416c14580410c5a02a405a403b806610f40bb83891e0a2b9437487130afe00ec033851b007900ee144843d0bb216342d481b70076242401ec0e712d500ee07f800e80670a2421e81770afe116c03d80b70076018c01983891e0a163c02d86eb0dce1bbc27885a90b5a1c7403a808700ae1ebc106403b80f6091c042403380c603d44ba40298706208a012c1b71209004e1ba802512022a8c0e3910503ae3c9c007807f014200cc1c28383002500967868aa3004e03f41ba80ad0256027474a8bc7020211ac2db878c800f009400380fc804b002c0048007083e056c056816700760094014802b02822e3c0e3873500ee0b0404a8021015500ae24d8092804b002c20f80ad02b606bc0158009000e2f1c00c812f0b3a1edc0e381d7013a00940108061017204dc065403b8016002411a83bb20ae002c01e818f083e00ac0048007005207ac010806b068e3b44071828b051e038405d807f00c210f473c4029883e02b40d780070f6e0096012833916b5009600387b70121001e06083c9003a056c056816700f2001c09b8e94800f0f0c0038b8f007600a401280cf013100a62fd8029019e1d4a060c49d0181026604c83d4820700bc13f8062806b107401a83c901f70d2c07d834901ae0084195835f019e012a07fc40506c5036606c834a81f709ec01040f587121aaa077ce8d0f7d03ae13e81890d5608840cd408b883e022c3b440e78516416a071c01b039d01567a2873b00aa3cf2070c291051602da06dc229027209ca06cc34901ab0c9c010403380020c440114025804a00ca05bc025016d030601280c0813b009404e4077804a01da033c02500cd00a60128028803b009400e40d3804a043a068c0250229004e0128012816700940594099804a0262046c02501190256012809480c300940304091804a0242065c0250d25030e01281228177009406940b1804a1522057c025047d028601289b48113009443c407f804a220a03dc025144501e60128d3080d700947e04063804a25e202fc02513210176012885480b300944d1404f804a20b2020c02512d100e6012899c806f00944574031804a256a017c025134900b6012899680573fd400dc1cd003602242ce4021804a0e6a00dc1c9006e0734045801b0042009416881148043006c04581cd004a416c16b401b8036073401a8005004238546b2803110224162010c1cd036a072400d802f000a00840318d911ac6124402081d30846017c70d8e29083e06ba010c035042e0014015833b006223640108d8b1abe383c0168e0c8043013c248871f213e00843b7867f060607a47508e1908e63632018c837035d00be01a8837004a0dd44a887b70139006e00d83c70161006e0e481cd006a006c0178f090062009473f8f151e0e2edc567807680631074017c01b039a02c4045841f20b600940698883016e018416b919e8037072401a82fa802f0014188830d1c25004600888a28007009c03f4001985e000c6138001184200c40618017184a006c053802f00023084247807b000a30b44f8812504aa127c602401b800230840018c27003600046108c2d006a2f4c259803918623ef41e181b51852115c397403980020f346104031867e2f4a00bc003184e000419c8c208007005c0018c2f038e00940a14017985e30141ba8017014e00d45e9926909e62d045fb4017985a00046108c2f0062309400b87070c3a00e419e8bd28073049401790e2802f005c061403180060dd418c8f11068d005e61780cb1859000e0018031002e029a018c03106ea00d41a34031800a00046108031014e0cf46168bd3025200046108c2f038a162c1ba83c90046117422386e30c3e49a403c40318006005e00282231861000661780c3036e02845e98031185a1c7c34187030d0a1b7c38586890c3e034401c82d500b212444f8872f0c8e3a9423e84ef02d63094878800500d608642a380010252304403c844701763a0472f85290e9a082a000c2d500b2124402e86830e062f4c0688003186204142598c2500d612c425784ad08fa161c5fb8017007219fc31d85ff0062035410c8f55182217740578b59184604fc0a68c2905da000206ac1c50f9630b2068c2d50186029c06a800501a201640e3821b1822095c0d881ab0de2))) (q (q (ReplayFast.packedGroup 5 0x540128029001a25f2014c031002a00942bf803d005a0064014828f1042018c1c488a30b46178c134816912ea01bc21e8f6101b2008400e8d3c805f001c06c4025a20a0092016c019005a00cc09c8019005a00bc00a882100c60e240378033107e228c2d18031818e20da017c019005a00cc7938019005a00cc09c801512a615fc014803d083e15ec01781f9200e228c031882107123ecc3748ef50dd61984360843d02ee1e0414480c9027e2a044b980df0a6208dc01880df19763df40d3807100e60112018c3ff12dd00be85b826302a21cf2016c019002a00b403a806b00c625f43bd8067005e254c22c896e805f0054016806b12fa3f3439d402d802a00b44be8015007a00c401789528063005400c877b00ce208429682431d0225ba017c0e3034a15cc09b80e515de03742cb823d01da0d72016c139004b006402b80308033009400a897701ce01aa00ac019005a00542f282b7005e2f1c01b824703e202dc05d806123f619dc33a871d0e26094c41481d502fe02ba01bc02d056e01ea017c02d005e00c64cf806700b500be0178015005a00ea017c019130a091c15b80150bca00bc8fd86790dde010403f402f856e018200cc02d010200bc00c805b134100be040802d056e00cc03f402d907e00c401b804f007200b40178831087a1fba016c03108b600dc0278039002a003c1c181791f4e1bcc33d8047005e20c44148621103a14e47a780e901da00b400e80d7006a026c14380d50efd013e00a81b7228d011e01b8039002a00c4007838303e220c407587ee807314940414037806200340144031802a07c45db882a805f07c400ac015005e003400a802f178e00e40278059006e09a4018403780a2011c01b405180b200540178bc70072013c13e8031966a003a00ac57f002a016c01c8081006e0a0c02d803900b2013c15b8f99016e091c02f80af02c5005600a8f27006100b620f8e7e802b15fc0278175001e005402d8059007209142968081006e1c9c33a87130a3603341298403005a05fc02f4015801e15fc41f80510be6060c480801500ea08ac15b829f012e0b4a00ac421030617cc11580b30af6084400a80ef0235014641f8037009e00e41c28241031100a6035802912fa00bc0f88830805301d403b8029009e00dc028862c805301ac03a802903e22b94451402980ea00a43f7407780ee022c02d407780b61554035d1051776016c03b800a80b7016c035407780ea3b4c2dc82c115e62eec4d08039133e22b44ac851b06f207e473e9051164619ac4c7871d16ae261203ac0d300ea25ac03b805b0582259a03bc07512d62f1c4b3805701a501d688280d280d7) (ReplayFast.packedGroup 4 0x40645518021002a00340e38e88800b00dc07e87b7084210640048015004200e402982b28007006c0c58057094e004c0e7841f01fa2edc0249009083e064c0638aa31e1a1dec79391050a8e000c0138fdb0346045c131851500962a04172802901a200cc0238041005a001400b824102620ffc29880df014a3eec02e402781b6005c0148047008218b402840139e4e129c00d9105038e107c01380fd1e1a004c2928e8f123e0a7a009cf27083e3c348828027161e064c0098bc7030617cc07c878c8027107c0138013085644140c980c71e1a071c793878d027e02fc54085d3005200b4019804700820ffc120803f192200bc4284057803a20da02ac1831f32076a00fc1d101c1003600f800c80a30744069404f831e0032023c1d100c101160e880ca8083074405d403d817a003201dc1d1015d00e604f800c806f3e4c006403383a20282018c1d100f900b60e880888053074403f402583a201ea00cc735001900560eb800c802302c40f0400d801a0b040068025002a2f1c4be882108b62edc008897b02de006449d8974804b031c00a800d004a2edc4bd4025802a00344b7841d030600f401284030d8625ca012c00700ca0f5a00cc00d1e0e16dc8018210801b00640128015001a25ec016803d00b60a4403a806312de116402a8952801b)) (q (ReplayFast.packedGroup 3 0x439c026400d800200c401a80d700760b0404683e6800b00040d74003800e003c0018005000206bc50b8043043a0ac2001c0030013000400840058012000e00d8007069600040ad80ad000e062c00180e3028200ac09d918a800700040ad849b000e003c0d780ad038e0064001828b003e044439d80448007000405681c70032056c0d781670316006c0158b8f0006003c0038001036a0094022803300a2029c563811104e207ec0f387871af1000e160806d004100060078003106e007401a80230036000450b8f0d00aa0c3c5658ca51bc200841ad834d018a376a001c0031e4e062c02b8037009e1f7c0028035176e) (ReplayFast.packedGroup 2 0x2c0008003000e2f1c00d80fa8003000c01a8001000a001c0d781e10012003c50b80f305610026000815b015a0014071800301ae00ac09d8e94800b0014001803501ae00040e38009007a003c00380ad02b601a450b849b202a00344c3801f042a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24480 : (runProg 6 (evenMask 217) (s24480,get4 s24480 0) p24480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u82 Z1000 82) 84) 116)
  have u92 := (R u116 (R u84 (R u82 Z1011 82) 84) 116)
  have u68 := (R u116 (R u84 (R u82 Z1012 82) 84) 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4766 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1274,Z5726,Z1274,Z1274⟩,⟨Z2248,(R (R (R Z6775 u68 68) u83 83) u110 110),Z2248,Z2248⟩,⟨Z3319,(R (R Z7678 u92 92) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u102 Z282 102),(R Z4897 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1514,(R Z5954 u68 68),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6893,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3633⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z5321,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1820,(R Z6234 u83 83),Z1820,Z1820⟩,⟨(R u49 Z2921 49),Z7106,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5467 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2040,Z6566,Z2040,Z2040⟩,⟨Z3182,(R Z7427 u92 92),Z3182,Z3182⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4802 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1304 26),Z5749,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u76 Z2287 76),(R (R Z6819 u68 68) u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3395,(R Z7703 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z349 u72 72),Z5089,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1550,(R Z6007 u68 68),Z1550,Z1550⟩,⟨(R u113 Z2634 113),Z6970,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3666⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R Z1894 u38 38),Z6323,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z2994 106),Z7123,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3862⟩,⟨⟨Z1053,Z5505,Z1053,Z1053⟩,⟨(R Z2104 u42 42),Z6627,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3232 63),(R Z7472 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4838 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1395 26),(R Z5782 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6837 u68 68) u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3505,Z7749,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z449 65),(R Z5128 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6062,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2745 113),Z6991,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u15 Z726 15),Z5408,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6460 u92 92),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u127 Z3062 127),Z7157,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3922⟩,⟨⟨(R u24 Z1091 24),(R Z5615 u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2170 106),Z6686,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3253 127),Z7612,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4864 u72 72) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1495,Z5834,Z1495,Z1495⟩,⟨Z2476,(R (R Z6865 u68 68) u110 110),Z2476,Z2476⟩,⟨Z3575,(R (R Z7792 u110 110) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5154 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6122 u92 92),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2841 127),Z7022,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3747⟩,⟨⟨(R u79 Z751 79),Z5443,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2009,(R Z6519 u110 110),Z2009,Z2009⟩,⟨(R u116 Z3114 116),(R Z7344 u83 83),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4148⟩,⟨⟨(R u24 Z1185 24),Z5661,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2204,(R (R Z6736 u68 68) u92 92),Z2204,Z2204⟩,⟨(R u63 Z3271 63),(R (R Z7650 u92 92) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4787 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5730,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6783 u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3326,(R (R Z7684 u92 92) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u102 Z292 102),(R Z4901 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1519 26),(R (R Z5966 u68 68) u83 83),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),(R Z6899 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),Z5325,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1827,(R Z6255 u83 83),Z1827,Z1827⟩,⟨(R u113 Z2946 113),(R Z7110 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5471 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2050,(R Z6587 u110 110),Z2050,Z2050⟩,⟨Z3196,(R Z7433 u92 92),Z3196,Z3196⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4808 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1311 26),(R Z5762 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2319,(R (R Z6823 u68 68) u92 92),Z2319,Z2319⟩,⟨Z3420,Z7713,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z369 24),Z5096,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6015 u68 68) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6975 u92 92),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3683⟩,⟨⟨Z691,Z5372,Z691,Z691⟩,⟨(R u102 Z1900 102),(R Z6402 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3018,Z7128,Z3018,Z3018⟩,Z3868⟩,⟨⟨Z1065,(R Z5588 u100 100),Z1065,Z1065⟩,⟨Z2109,(R Z6640 u110 110),Z2109,Z2109⟩,⟨(R u63 Z3237 63),(R Z7569 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4847 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R Z5786 u100 100),Z1447,Z1447⟩,⟨Z2401,(R Z6843 u68 68),Z2401,Z2401⟩,⟨Z3524,(R Z7761 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z465 26),Z5137,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6071,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u38 38),(R Z6999 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3725⟩,⟨⟨(R u15 Z732 15),Z5413,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6479 u92 92) u110 110),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3083,(R Z7169 u110 110),Z3083,Z3083⟩,(R Z4008 u72 72)⟩,⟨⟨(R u82 Z1108 82),Z5641,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u106 Z2177 106),(R Z6698 u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3258 127),(R Z7632 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4877 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1500,Z5857,Z1500,Z1500⟩,⟨Z2498,(R (R Z6870 u68 68) u110 110),Z2498,Z2498⟩,⟨Z3591,(R Z7814 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z550 79),Z5183,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1786,Z6135,Z1786,Z1786⟩,⟨(R u127 Z2850 127),Z7030,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩,⟨⟨(R u79 Z755 79),Z5451,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z6535,Z2016,Z2016⟩,⟨(R u63 Z3128 63),(R Z7357 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4176⟩,⟨⟨(R u24 Z1192 24),(R Z5670 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2214,(R Z6740 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3291 127),(R (R Z7658 u92 92) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4793 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1289 26),Z5741,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 Z2271 106),(R (R Z6806 u68 68) u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3357,Z7690,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z308 15),Z5075,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1535,(R Z5978 u68 68),Z1535,Z1535⟩,⟨(R u49 Z2547 49),(R Z6927 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3647⟩,⟨⟨(R u79 Z646 79),Z5348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1836,(R Z6290 u83 83),Z1836,Z1836⟩,⟨(R u113 Z2955 113),(R (R Z7114 u92 92) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3845⟩,⟨⟨(R Z940 u20 20),Z5496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2056 u38 38),Z6599,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3210,Z7437,Z3210,Z3210⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4812 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1363,(R Z5766 u100 100),Z1363,Z1363⟩,⟨(R Z2344 u110 110),(R (R Z6828 u68 68) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3456,(R Z7723 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z375,Z5100,Z375,Z375⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6027 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),(R (R Z6980 u92 92) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3690⟩,⟨⟨Z697,(R Z5379 u100 100),Z697,Z697⟩,⟨Z1911,Z6430,Z1911,Z1911⟩,⟨(R u63 Z3037 63),Z7140,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3878⟩,⟨⟨(R Z1074 u81 81),Z5603,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u106 Z2115 106),(R Z6660 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3242 63),Z7587,(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4524⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4854 u72 72),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1469,Z5824,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6851 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3550,Z7771,Z3550,Z3550⟩⟩,⟨⟨(R u106 Z492 106),Z5143,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6083,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z7008,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3732⟩,⟨⟨(R u79 Z742 79),Z5431,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,Z6494,Z1989,Z1989⟩,⟨Z3094,(R (R Z7332 u83 83) u92 92),Z3094,Z3094⟩,(R Z4032 u72 72)⟩,⟨⟨Z1129,Z5648,Z1129,Z1129⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6713 u68 68),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3263 127),(R Z7638 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4648⟩⟩,⟨⟨⟨Z249,(R Z4881 u72 72),Z249,Z249⟩,⟨Z1504,Z5863,Z1504,Z1504⟩,⟨(R Z2504 u110 110),(R (R Z6876 u68 68) u118 118),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,(R Z7823 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z557 79),Z5188,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z6147,Z1808,Z1808⟩,⟨(R u24 Z2863 24),(R (R Z7056 u83 83) u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3763⟩,⟨⟨(R u15 Z761 15),Z5456,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2028,Z6543,Z2028,Z2028⟩,⟨(R u127 Z3153 127),(R (R Z7381 u83 83) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4272⟩,⟨⟨(R u24 Z1202 24),Z5707,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2229,(R (R Z6744 u68 68) u110 110),Z2229,Z2229⟩,⟨(R u127 Z3295 127),(R Z7667 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4756 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4797 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1295 26),Z5745,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u76 Z2278 76),(R Z6811 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3375,Z7697,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z341 79),Z5084,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1546,(R Z5990 u68 68),Z1546,Z1546⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6939,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3656⟩,⟨⟨(R u79 Z657 79),Z5360,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z6302 u92 92),Z1871,Z1871⟩,⟨Z2965,Z7119,Z2965,Z2965⟩,Z3858⟩,⟨⟨Z1046,Z5501,Z1046,Z1046⟩,⟨(R u102 Z2070 102),Z6611,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3226 u110 110),Z7448,(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4452⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4834 u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5776 u100 100),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2352,(R Z6832 u68 68),Z2352,Z2352⟩,⟨Z3467,Z7734,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z426 1),Z5123,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1617 24),(R Z6038 u83 83),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2738 113),Z6985,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨(R Z720 u110 110),Z5394,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1951 102),Z6447,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3051 127),Z7151,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩,⟨⟨(R u24 Z1079 24),Z5607,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2135,(R Z6675 u110 110),Z2135,Z2135⟩,⟨(R u127 Z3249 127),Z7596,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4858 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1479,Z5829,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6861 u68 68) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3566,Z7781,Z3566,Z3566⟩⟩,⟨⟨(R u106 Z503 106),Z5147,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6098,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z7017,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3742⟩,⟨⟨(R u79 Z746 79),Z5439,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2002,Z6507,Z2002,Z2002⟩,⟨(R u116 Z3099 116),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4047 u72 72)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),Z5655,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2191,(R Z6726 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3267 63),(R Z7643 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4688⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4891 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1510,Z5868,Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R (R Z6883 u68 68) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3618,(R Z7829 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5314,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1814 u100 100),(R Z6156 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2902 116),Z7081,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3769⟩,⟨⟨(R u15 Z768 15),Z5461,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2036,(R Z6555 u110 110),Z2036,Z2036⟩,⟨(R u127 Z3164 127),(R Z7411 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4304⟩,⟨⟨Z1235,(R Z5713 u100 100),Z1235,Z1235⟩,⟨Z2240,(R (R Z6768 u68 68) u83 83),Z2240,Z2240⟩,⟨(R u127 Z3299 127),(R Z7672 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R Z4762 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4767 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1277,Z5727,Z1277,Z1277⟩,⟨Z2250,(R (R (R Z6777 u68 68) u83 83) u118 118),Z2250,Z2250⟩,⟨Z3320,(R (R Z7680 u92 92) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u102 Z283 102),(R Z4898 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1516,(R Z5955 u68 68),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6894,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3635⟩,⟨⟨Z618,Z5322,Z618,Z618⟩,⟨Z1822,(R Z6242 u83 83),Z1822,Z1822⟩,⟨(R u49 Z2932 49),(R Z7107 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5468 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2047,Z6567,Z2047,Z2047⟩,⟨Z3185,(R Z7429 u92 92),Z3185,Z3185⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4803 u72 72) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1307 26),Z5750,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2295,(R (R Z6820 u68 68) u92 92),Z2295,Z2295⟩,⟨Z3412,Z7707,Z3412,Z3412⟩⟩,⟨⟨(R u24 Z359 24),Z5091,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1551 u90 90),(R Z6008 u68 68),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 Z2678 116),(R Z6971 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3668⟩,⟨⟨Z688,Z5369,Z688,Z688⟩,⟨(R Z1896 u38 38),Z6330,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z2997 106),(R Z7124 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3863⟩,⟨⟨Z1057,Z5506,Z1057,Z1057⟩,⟨(R Z2105 u42 42),Z6631,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7481 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4839 u72 72) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1398 26),(R Z5783 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2372 u38 38),(R Z6838 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3517,(R Z7752 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z450 65),Z5134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,Z6063,Z1659,Z1659⟩,⟨(R Z2750 u118 118),Z6992,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3721⟩,⟨⟨(R u15 Z727 15),Z5409,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6463 u92 92),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u24 Z1092 24),(R Z5616 u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2171 106),Z6687,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3254 127),Z7613,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4865 u72 72) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨Z2477,(R (R Z6867 u68 68) u118 118),Z2477,Z2477⟩,⟨Z3578,(R Z7801 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5155 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6126,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2846 127),Z7026,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3749⟩,⟨⟨(R u79 Z752 79),(R Z5444 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2010,(R Z6526 u118 118),Z2010,Z2010⟩,⟨(R Z3120 u92 92),(R Z7346 u83 83),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4152 u100 100)⟩,⟨⟨(R u24 Z1186 24),Z5662,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2205,(R Z6737 u68 68),Z2205,Z2205⟩,⟨(R u63 Z3272 63),(R Z7651 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4788 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5731,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6786 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3352,(R (R Z7687 u92 92) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u102 Z293 102),(R Z4902 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1528,(R (R Z5967 u68 68) u83 83),Z1528,Z1528⟩,⟨(R u113 Z2537 113),Z6900,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u15 Z622 15),Z5326,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1829,(R (R Z6278 u83 83) u110 110),Z1829,Z1829⟩,⟨(R u113 Z2947 113),(R Z7111 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩,⟨⟨(R u84 (R u82 Z902 82) 84),(R Z5472 u100 100),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R Z2051 u38 38),(R Z6588 u110 110),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3197,Z7434,Z3197,Z3197⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4809 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,(R Z5763 u100 100),Z1341,Z1341⟩,⟨Z2339,(R (R Z6824 u68 68) u92 92),Z2339,Z2339⟩,⟨Z3451,(R Z7714 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z370 24),Z5097,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6016 u68 68) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6976 u92 92),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3684⟩,⟨⟨Z693,(R Z5374 u100 100),Z693,Z693⟩,⟨(R u102 Z1901 102),Z6406,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3024 63),Z7130,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3873⟩,⟨⟨(R Z1070 u81 81),(R Z5598 u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u106 Z2110 106),(R Z6647 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3239 63),(R Z7571 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4500⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4849 u72 72) u100 100),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1452,(R Z5787 u100 100),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6844 u68 68) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3525,Z7762,Z3525,Z3525⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5138 u100 100),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6075,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u38 38),Z7002,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3726⟩,⟨⟨(R u15 Z734 15),Z5414,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z6486 u92 92) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3087,(R Z7172 u118 118),Z3087,Z3087⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z1110,Z5643,Z1110,Z1110⟩,⟨(R u106 Z2178 106),(R Z6699 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3259 127),(R Z7633 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4878 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1501 26),Z5858,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2501 u110 110),(R (R Z6872 u68 68) u118 118),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3593,(R Z7819 u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z551 79),Z5184,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1787,Z6136,Z1787,Z1787⟩,⟨(R u127 Z2852 127),(R (R Z7032 u110 110) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩,⟨⟨(R u79 Z757 79),Z5452,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2024,Z6536,Z2024,Z2024⟩,⟨(R u63 Z3140 63),(R Z7363 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4184⟩,⟨⟨(R u24 Z1196 24),(R Z5671 u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2217,(R Z6741 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3292 127),(R Z7659 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4794 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1291 26),Z5742,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6807 u68 68),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3359,Z7692,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z309 15),Z5077,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1540,(R (R Z5982 u68 68) u92 92),Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R Z6931 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3649⟩,⟨⟨(R u79 Z647 79),Z5349,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1839 u52 52),(R Z6291 u83 83),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2956 113),(R (R Z7116 u92 92) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩,⟨⟨(R Z941 u20 20),Z5497,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z2058 102),Z6600,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3216,Z7439,Z3216,Z3216⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4827 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1364,(R Z5767 u100 100),Z1364,Z1364⟩,⟨(R Z2345 u110 110),(R Z6829 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3458,(R Z7725 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z406,Z5101,Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6981 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3691⟩,⟨⟨Z714,(R Z5380 u100 100),Z714,Z714⟩,⟨Z1913,(R Z6434 u110 110),Z1913,Z1913⟩,⟨(R u127 Z3045 127),Z7144,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3879⟩,⟨⟨(R Z1075 u81 81),Z5604,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2116 106),(R Z6667 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3244 63),Z7588,(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4532⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4855 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1470,Z5825,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6852 u68 68) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3551,Z7776,Z3551,Z3551⟩⟩,⟨⟨(R u76 Z496 76),Z5144,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6087 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z7011,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩,⟨⟨(R u79 Z743 79),Z5432,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,Z6495,Z1990,Z1990⟩,⟨(R Z3095 u52 52),(R (R Z7333 u83 83) u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u24 Z1130 24),Z5649,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6719 u68 68) u92 92),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3264,(R (R Z7639 u92 92) u110 110),Z3264,Z3264⟩,Z4676⟩⟩,⟨⟨⟨Z258,(R Z4882 u72 72),Z258,Z258⟩,⟨(R u26 Z1506 26),Z5864,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2505,(R Z6877 u68 68),Z2505,Z2505⟩,⟨Z3614,(R Z7825 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z595 76),Z5189,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1809,Z6150,Z1809,Z1809⟩,⟨(R u24 Z2875 24),(R Z7057 u83 83),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3764⟩,⟨⟨(R u15 Z762 15),Z5458,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,Z6546,Z2029,Z2029⟩,⟨(R u127 Z3154 127),(R Z7382 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4276 u100 100)⟩,⟨⟨(R u24 (R Z1204 u20 20) 24),(R Z5709 u100 100),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2236,(R (R Z6746 u68 68) u118 118),Z2236,Z2236⟩,⟨(R u127 Z3296 127),(R Z7668 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4757 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4798 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1298 26),Z5746,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2280 106),(R Z6813 u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3376,Z7698,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z343 79),Z5085,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1547 u90 90),(R Z5991 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6941,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3661⟩,⟨⟨(R u79 Z658 79),(R Z5363 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,Z6310,Z1886,Z1886⟩,⟨(R u26 Z2978 26),Z7120,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3859⟩,⟨⟨Z1048,Z5502,Z1048,Z1048⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6615 u110 110),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7456,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4835 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5778 u100 100),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2358,(R Z6833 u68 68),Z2358,Z2358⟩,⟨Z3498,Z7736,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z440 65),Z5125,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1629,(R Z6039 u83 83),Z1629,Z1629⟩,⟨(R u113 Z2739 113),Z6987,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R Z721 u110 110),Z5404,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1954 102),(R Z6450 u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3056 127),Z7152,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3883⟩,⟨⟨(R u24 Z1080 24),(R Z5609 u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u106 Z2164 106),(R Z6676 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3250 127),Z7598,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4860 u72 72) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1480,Z5831,Z1480,Z1480⟩,⟨Z2454,(R Z6862 u68 68),Z2454,Z2454⟩,⟨Z3569,(R Z7787 u110 110),Z3569,Z3569⟩⟩,⟨⟨Z512,(R Z5149 u100 100),Z512,Z512⟩,⟨(R (R Z1734 u38 38) u42 42),Z6099,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R Z7018 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3743⟩,⟨⟨(R u79 Z747 79),Z5440,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2004,Z6514,Z2004,Z2004⟩,⟨(R u116 Z3105 116),(R (R (R Z7341 u83 83) u92 92) u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4048 u72 72)⟩,⟨⟨(R Z1179 u88 88),Z5657,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2192,(R (R Z6727 u68 68) u110 110),Z2192,Z2192⟩,⟨(R u63 Z3268 63),(R Z7644 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4692⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4892 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1511 26),Z5869,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2515 49),(R Z6889 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3619,(R Z7832 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z5315,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1815 u100 100),(R Z6163 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7095 u92 92),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3771⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5462,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2037,(R Z6556 u110 110),Z2037,Z2037⟩,⟨(R u127 Z3165 127),Z7422,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4308⟩,⟨⟨(R u26 Z1236 26),(R Z5714 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,(R (R Z6769 u68 68) u83 83),Z2241,Z2241⟩,⟨(R u127 Z3300 127),(R Z7673 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R Z4763 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4784 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1280,Z5728,Z1280,Z1280⟩,⟨Z2259,(R (R Z6781 u68 68) u92 92),Z2259,Z2259⟩,⟨Z3324,(R Z7681 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z290,(R Z4899 u72 72),Z290,Z290⟩,⟨(R u26 Z1517 26),(R Z5956 u68 68),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2532 113),Z6895,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3637⟩,⟨⟨(R u15 Z619 15),Z5323,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1823,(R Z6250 u83 83),Z1823,Z1823⟩,⟨(R u113 Z2940 113),(R Z7108 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩,⟨⟨(R u79 Z794 79),(R Z5469 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2048,Z6575,Z2048,Z2048⟩,⟨Z3194,(R (R Z7430 u92 92) u110 110),Z3194,Z3194⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4805 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5751,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2300,(R (R Z6821 u68 68) u92 92),Z2300,Z2300⟩,⟨Z3413,(R Z7708 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z365 24),(R Z5092 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1552 u90 90),(R Z6010 u68 68),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6972 u92 92),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3670⟩,⟨⟨Z689,Z5370,Z689,Z689⟩,⟨Z1897,(R Z6335 u110 110),Z1897,Z1897⟩,⟨(R u106 Z3003 106),(R Z7126 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3864⟩,⟨⟨Z1058,Z5507,Z1058,Z1058⟩,⟨(R Z2107 u42 42),Z6635,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3234 63),(R Z7567 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4845 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,(R Z5784 u100 100),Z1401,Z1401⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6839 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3519,Z7753,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z452 65),Z5135,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6064,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),Z6994,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3722⟩,⟨⟨(R u15 Z728 15),Z5411,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6474 u92 92),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3068,Z7166,Z3068,Z3068⟩,(R Z3988 u72 72)⟩,⟨⟨Z1096,Z5628,Z1096,Z1096⟩,⟨(R u106 Z2172 106),(R (R Z6695 u110 110) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3256 127),Z7617,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4866 u72 72) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1497,Z5854,Z1497,Z1497⟩,⟨Z2478,(R Z6868 u68 68),Z2478,Z2478⟩,⟨Z3579,(R Z7808 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5156 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z7027 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨(R u79 Z753 79),Z5448,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2013,Z6530,Z2013,Z2013⟩,⟨Z3124,(R (R Z7351 u83 83) u118 118),Z3124,Z3124⟩,Z4168⟩,⟨⟨(R u24 Z1190 24),(R Z5668 u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2210,(R Z6738 u68 68),Z2210,Z2210⟩,⟨(R u63 Z3273 63),(R Z7653 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4789 u72 72) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5739,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6788 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3353,Z7688,Z3353,Z3353⟩⟩,⟨⟨(R Z294 u72 72),(R Z4903 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1529,(R (R Z5968 u68 68) u83 83),Z1529,Z1529⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6921 u83 83),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),Z5341,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1831,(R (R Z6280 u83 83) u110 110),Z1831,Z1831⟩,⟨(R u113 Z2952 113),(R Z7112 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z5486,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z2052 u38 38),(R Z6595 u118 118),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3200,Z7435,Z3200,Z3200⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4810 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R Z5764 u100 100),Z1343,Z1343⟩,⟨(R Z2342 u110 110),(R (R (R Z6825 u68 68) u92 92) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3452,(R Z7716 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z372 24),Z5098,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6023 u68 68) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6977 u92 92),Z2700,Z2700⟩,Z3686⟩,⟨⟨Z694,(R Z5376 u100 100),Z694,Z694⟩,⟨(R u102 Z1905 102),Z6410,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3025 63),Z7132,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3874⟩,⟨⟨(R Z1071 u81 81),Z5600,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u106 Z2112 106),Z6651,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3240 63),(R Z7577 u92 92),(R u63 Z3240 63),(R u63 Z3240 63)⟩,Z4512⟩⟩,⟨⟨⟨Z148,(R Z4851 u72 72),Z148,Z148⟩,⟨Z1466,(R Z5788 u100 100),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6846 u68 68) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3546,(R (R Z7764 u110 110) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z486 76),Z5140,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6079,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u38 38),Z7004,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3727⟩,⟨⟨(R u15 Z735 15),Z5415,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z6490 u92 92),Z1977,Z1977⟩,⟨(R Z3092 u52 52),(R Z7325 u83 83),(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u82 Z1119 82),Z5645,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u106 Z2182 106),(R Z6700 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3260 127),(R Z7634 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4636⟩⟩,⟨⟨⟨Z244,(R Z4879 u72 72),Z244,Z244⟩,⟨Z1502,Z5859,Z1502,Z1502⟩,⟨(R Z2502 u110 110),(R Z6873 u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3595,(R Z7821 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z555 79),Z5185,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,Z6139,Z1789,Z1789⟩,⟨Z2855,(R Z7033 u110 110),Z2855,Z2855⟩,Z3761⟩,⟨⟨Z758,Z5453,Z758,Z758⟩,⟨Z2025,Z6538,Z2025,Z2025⟩,⟨(R u127 Z3151 127),(R Z7365 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4188⟩,⟨⟨(R u24 Z1197 24),Z5698,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2223,(R Z6742 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3293 127),(R Z7662 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4752 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4795 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1292 26),Z5743,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2274,(R Z6808 u68 68),Z2274,Z2274⟩,⟨Z3372,(R Z7695 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z320 15),(R Z5078 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1541,(R (R Z5984 u68 68) u92 92),Z1541,Z1541⟩,⟨Z2594,(R Z6934 u92 92),Z2594,Z2594⟩,Z3651⟩,⟨⟨(R u79 Z648 79),Z5350,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1841 u52 52),(R Z6292 u83 83),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u113 Z2958 113),(R Z7117 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩,⟨⟨Z1023,Z5498,Z1023,Z1023⟩,⟨(R u102 Z2059 102),Z6603,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7442 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4828 u72 72) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1366,(R Z5774 u100 100),Z1366,Z1366⟩,⟨Z2347,(R Z6830 u68 68),Z2347,Z2347⟩,⟨Z3460,(R Z7729 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z414 1),Z5116,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6030,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6982,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨Z718,(R Z5381 u100 100),Z718,Z718⟩,⟨Z1917,(R Z6436 u110 110),Z1917,Z1917⟩,⟨(R u127 Z3049 127),Z7145,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩,⟨⟨Z1076,Z5605,Z1076,Z1076⟩,⟨Z2121,Z6671,Z2121,Z2121⟩,⟨(R u63 Z3247 63),Z7590,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4536⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4856 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1471,Z5827,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6858 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3563,Z7777,Z3563,Z3563⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z5145,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1712,(R Z6088 u110 110),Z1712,Z1712⟩,⟨(R u63 Z2820 63),Z7015,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3735⟩,⟨⟨(R u79 Z744 79),(R Z5433 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1999,Z6499,Z1999,Z1999⟩,⟨(R Z3096 u52 52),(R (R Z7336 u83 83) u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u24 Z1136 24),Z5650,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6720 u68 68),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3265 63),(R (R Z7641 u92 92) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4680⟩⟩,⟨⟨⟨Z261,(R Z4889 u72 72),Z261,Z261⟩,⟨(R u26 Z1507 26),Z5865,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2509 49),(R (R (R Z6879 u68 68) u110 110) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3615,Z7826,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z604 76),Z5191,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1812 u100 100),Z6151,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u52 52),(R Z7067 u83 83),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5459,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2030,Z6547,Z2030,Z2030⟩,⟨(R u127 Z3162 127),(R (R Z7394 u83 83) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4292⟩,⟨⟨(R u24 (R Z1205 u20 20) 24),(R Z5711 u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2237,(R Z6747 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3297 127),(R (R Z7669 u92 92) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R (R Z4758 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4800 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1300 26),Z5747,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6817 u68 68),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3378,Z7700,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z344 79),Z5086,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1548 u90 90),(R Z5992 u68 68),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6944 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3663⟩,⟨⟨(R u79 Z659 79),Z5365,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z6311,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2986 u42 42),Z7121,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩,⟨⟨Z1051,Z5503,Z1051,Z1051⟩,⟨Z2083,(R Z6616 u110 110),Z2083,Z2083⟩,⟨(R (R Z3228 u110 110) u118 118),Z7469,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,Z4460⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4836 u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1390 u92 92),(R Z5779 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2364,(R Z6834 u68 68),Z2364,Z2364⟩,⟨Z3500,(R Z7739 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z441 65),Z5126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6050,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2743 113),(R Z6988 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨(R Z722 u110 110),Z5405,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1957 102),(R Z6454 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3057 127),(R Z7154 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3885⟩,⟨⟨Z1086,(R Z5613 u100 100),Z1086,Z1086⟩,⟨(R u106 Z2165 106),(R Z6682 u118 118),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3251 127),Z7600,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4862 u72 72) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1490,Z5832,Z1490,Z1490⟩,⟨Z2465,(R Z6863 u68 68),Z2465,Z2465⟩,⟨Z3572,(R Z7789 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z525 15),(R Z5152 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1735 u38 38),(R Z6106 u83 83),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7020 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩,⟨⟨(R u79 Z748 79),Z5441,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2006,Z6515,Z2006,Z2006⟩,⟨(R u116 Z3108 116),(R (R Z7342 u83 83) u92 92),(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4140⟩,⟨⟨(R (R Z1180 u83 83) u88 88),Z5659,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2193,(R (R Z6729 u68 68) u118 118),Z2193,Z2193⟩,⟨(R u63 Z3269 63),(R Z7645 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4696⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z4894 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1512 26),Z5870,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),Z6890,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3620⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z5316,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1817,Z6166,Z1817,Z1817⟩,⟨Z2912,Z7096,Z2912,Z2912⟩,Z3773⟩,⟨⟨(R u79 Z787 79),Z5463,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2038,(R Z6562 u118 118),Z2038,Z2038⟩,⟨(R u127 Z3166 127),(R Z7423 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4320⟩,⟨⟨(R u26 Z1238 26),(R Z5715 u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2242,(R (R Z6772 u68 68) u83 83),Z2242,Z2242⟩,⟨Z3317,(R (R Z7676 u92 92) u118 118),Z3317,Z3317⟩,(R Z4764 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4786 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5729,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2263 u42 42),(R Z6782 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3325,(R (R (R Z7683 u92 92) u110 110) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u102 Z291 102),(R Z4900 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1518 26),(R Z5959 u68 68),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),(R Z6897 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u15 Z620 15),Z5324,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1825,(R Z6254 u83 83),Z1825,Z1825⟩,⟨(R u113 Z2943 113),(R Z7109 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5470 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2049,Z6580,Z2049,Z2049⟩,⟨Z3195,(R (R Z7432 u92 92) u118 118),Z3195,Z3195⟩,Z4348⟩⟩,⟨⟨⟨Z35,(R Z4807 u72 72),Z35,Z35⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5752,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2318,(R (R Z6822 u68 68) u92 92),Z2318,Z2318⟩,⟨Z3415,Z7712,Z3415,Z3415⟩⟩,⟨⟨Z366,Z5094,Z366,Z366⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6011 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6973 u92 92),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3680⟩,⟨⟨Z690,Z5371,Z690,Z690⟩,⟨(R u102 Z1899 102),(R Z6343 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7127,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3866⟩,⟨⟨Z1063,Z5508,Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R Z6639 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7568 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4846 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1407 26),(R Z5785 u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6841 u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3521,Z7754,Z3521,Z3521⟩⟩,⟨⟨Z459,Z5136,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u38 38),Z6996,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3724⟩,⟨⟨(R u15 Z731 15),Z5412,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6476 u92 92),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3071,(R (R Z7168 u110 110) u118 118),Z3071,Z3071⟩,(R Z3992 u72 72)⟩,⟨⟨(R u82 Z1107 82),Z5639,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u106 Z2176 106),(R (R Z6696 u110 110) u118 118),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3257 127),(R Z7629 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4867 u72 72) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨Z2479,(R Z6869 u68 68),Z2479,Z2479⟩,⟨Z3589,(R (R Z7813 u110 110) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5168,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1770,Z6131,Z1770,Z1770⟩,⟨(R u127 Z2849 127),(R Z7029 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩,⟨⟨(R u79 Z754 79),Z5450,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,Z6531,Z2015,Z2015⟩,⟨(R u63 Z3127 63),(R Z7355 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4172⟩,⟨⟨(R u24 Z1191 24),(R Z5669 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2212,(R Z6739 u68 68),Z2212,Z2212⟩,⟨(R u63 Z3274 63),(R Z7655 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4791 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1287 u81 81),Z5740,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2269 106),(R (R Z6791 u68 68) u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3355,Z7689,Z3355,Z3355⟩⟩,⟨⟨Z300,Z5073,Z300,Z300⟩,⟨Z1534,(R Z5972 u68 68),Z1534,Z1534⟩,⟨(R u49 Z2546 49),(R Z6922 u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3645⟩,⟨⟨(R u79 Z645 79),(R Z5342 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1833,(R (R Z6286 u83 83) u118 118),Z1833,Z1833⟩,⟨(R u113 Z2953 113),(R Z7113 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩,⟨⟨(R Z938 u20 20),Z5495,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2054 u38 38),(R Z6596 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3203,Z7436,Z3203,Z3203⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1362,(R Z5765 u100 100),Z1362,Z1362⟩,⟨(R Z2343 u110 110),(R (R (R Z6827 u68 68) u92 92) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3454,Z7717,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z373 24),Z5099,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6024 u68 68) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6978 u92 92) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3689⟩,⟨⟨Z695,(R Z5378 u100 100),Z695,Z695⟩,⟨(R u102 Z1906 102),Z6411,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3035 63),Z7136,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3875⟩,⟨⟨(R Z1072 u81 81),Z5602,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u106 Z2113 106),(R Z6659 u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3241 63),Z7581,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4516 u100 100)⟩⟩,⟨⟨⟨Z154,(R Z4853 u72 72),Z154,Z154⟩,⟨Z1468,Z5823,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6849 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3547,Z7769,Z3547,Z3547⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5142,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z7007 u118 118),Z2806,Z2806⟩,Z3729⟩,⟨⟨(R u15 Z741 15),Z5416,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R Z6492 u92 92),Z1978,Z1978⟩,⟨(R Z3093 u52 52),(R Z7331 u83 83),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4028 u72 72)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5647,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6711 u118 118),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3261 127),(R Z7636 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4644⟩⟩,⟨⟨⟨Z247,(R Z4880 u72 72),Z247,Z247⟩,⟨Z1503,Z5860,Z1503,Z1503⟩,⟨(R Z2503 u110 110),(R (R Z6874 u68 68) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3596,Z7822,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z556 79),Z5187,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1791,Z6143,Z1791,Z1791⟩,⟨Z2859,(R Z7036 u118 118),Z2859,Z2859⟩,Z3762⟩,⟨⟨(R u15 Z760 15),(R Z5454 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2027,Z6539,Z2027,Z2027⟩,⟨(R u127 Z3152 127),(R Z7377 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4256⟩,⟨⟨(R u24 Z1198 24),Z5704,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2224,(R Z6743 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3294 127),(R (R Z7663 u92 92) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z4753 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4796 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1294 26),Z5744,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u76 Z2275 76),(R Z6809 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3373,Z7696,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z340 79),Z5083,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1542,(R Z5988 u68 68),Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z6935,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3654⟩,⟨⟨(R u79 Z656 79),Z5352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1844 u52 52),Z6298,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2961,Z7118,Z2961,Z2961⟩,Z3854⟩,⟨⟨Z1045,Z5500,Z1045,Z1045⟩,⟨Z2064,Z6607,Z2064,Z2064⟩,⟨(R Z3225 u118 118),Z7446,(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4448⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4832 u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1367,(R Z5775 u100 100),Z1367,Z1367⟩,⟨Z2351,(R Z6831 u68 68),Z2351,Z2351⟩,⟨Z3465,(R Z7732 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z415 1),(R Z5117 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,Z6031,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6983,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨(R Z719 u110 110),Z5393,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1923,(R Z6442 u118 118),Z1923,Z1923⟩,⟨(R u127 Z3050 127),(R Z7148 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩,⟨⟨(R u24 Z1078 24),Z5606,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2125,(R Z6674 u110 110),Z2125,Z2125⟩,⟨(R u127 Z3248 127),Z7592,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4540⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4857 u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1478,Z5828,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6859 u68 68) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3564,(R Z7778 u110 110),Z3564,Z3564⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z5146,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1728,(R Z6095 u118 118),Z1728,Z1728⟩,⟨(R u63 Z2823 63),Z7016,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3739⟩,⟨⟨(R u79 Z745 79),Z5437,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,Z6500,Z2001,Z2001⟩,⟨(R Z3097 u52 52),(R (R Z7338 u83 83) u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4044 u72 72)⟩,⟨⟨(R (R Z1176 u83 83) u88 88),(R Z5653 u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6724 u68 68),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3266 63),(R Z7642 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4684⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4890 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1508,Z5867,Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R (R Z6880 u68 68) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3616,(R (R Z7828 u110 110) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z5192,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1813 u100 100),(R Z6155 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2891 116),(R Z7070 u92 92),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3767⟩,⟨⟨(R u15 Z767 15),Z5460,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2035,Z6551,Z2035,Z2035⟩,⟨(R u127 Z3163 127),(R (R Z7397 u83 83) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4300⟩,⟨⟨(R u24 (R Z1208 u20 20) 24),(R Z5712 u100 100),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2238,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2238,Z2238⟩,⟨(R u127 Z3298 127),(R (R Z7671 u92 92) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R Z4760 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4801 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1301 26),Z5748,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6818 u68 68) u92 92),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3380,(R Z7701 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z346 79),Z5087,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1549 u90 90),(R Z5999 u68 68),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),Z6945,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩,⟨⟨(R u79 Z660 79),Z5367,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),Z6316,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2992,Z7122,Z2992,Z2992⟩,Z3861⟩,⟨⟨Z1052,Z5504,Z1052,Z1052⟩,⟨Z2095,(R Z6623 u118 118),Z2095,Z2095⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7470 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,Z4464⟩⟩,⟨⟨⟨Z88,(R Z4837 u72 72),Z88,Z88⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5780 u100 100),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6835 u68 68) u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3501,Z7743,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z446 65),Z5127,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1656 u88 88),(R Z6054 u92 92),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6990 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R Z723 u110 110),Z5406,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1963 102),(R Z6456 u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3061 127),(R Z7156 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3886⟩,⟨⟨(R u24 Z1090 24),(R Z5614 u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2166 106),(R Z6683 u118 118),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3252 127),Z7611,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4863 u72 72) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1494,Z5833,Z1494,Z1494⟩,⟨Z2475,(R Z6864 u68 68),Z2475,Z2475⟩,⟨Z3574,Z7790,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z531 15),(R Z5153 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u42 42),Z6118,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2840 127),Z7021,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩,⟨⟨(R u79 Z749 79),Z5442,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2007,(R Z6518 u110 110),Z2007,Z2007⟩,⟨(R u116 Z3111 116),(R Z7343 u83 83),(R u116 Z3111 116),(R u116 Z3111 116)⟩,Z4144⟩,⟨⟨(R u24 Z1184 24),Z5660,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2203,(R Z6730 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3270 63),(R Z7647 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4708⟩⟩,⟨⟨⟨Z281,(R Z4896 u72 72),Z281,Z281⟩,⟨(R u26 Z1513 26),Z5871,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2524 49),Z6892,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5317 u100 100),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1819,Z6167,Z1819,Z1819⟩,⟨(R u49 Z2920 49),Z7100,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩,⟨⟨(R u79 Z788 79),(R Z5465 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,(R Z6563 u118 118),Z2039,Z2039⟩,⟨Z3177,(R Z7424 u92 92),Z3177,Z3177⟩,Z4324⟩,⟨⟨Z1273,(R Z5716 u100 100),Z1273,Z1273⟩,⟨Z2247,(R (R Z6774 u68 68) u83 83),Z2247,Z2247⟩,⟨Z3318,(R Z7677 u92 92),Z3318,Z3318⟩,(R Z4765 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24480 ok24480)
