import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s27369 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 12953428113) (lf 981879282807242796) (lf 12953428113) (lf 12953428113)) (node (lf 67626206978123) (lf 118760075100216) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781975) (lf 1044953870738718740) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 963877535123947578) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 9298140900131284402234) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 122610043666506) (lf 843877) (lf 843877)) (node (lf 1153060609606975724) (lf 7453376411968333201450) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537051025421) (lf 95667175981102) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468229558850871362) (lf 666609717040283660) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 136904835899593) (lf 8560036924712169029644) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 8560235107285029503032) (lf 3424537) (lf 3424537))) (node (node (lf 3691372583) (lf 6863008536317934354460) (lf 3691372583) (lf 3691372583)) (node (lf 1974479) (lf 1044916484390510612) (lf 1974479) (lf 1974479)) (node (lf 1657386792662171752) (lf 972868788909555732) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277139) (lf 9003002008747719229510) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1220741) (lf 13087408212) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 7084387489496965791790) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 111057050353724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 7231925408891845099558) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 8855446067257749012544) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 1062964968028889170) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 882803388063383602) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 102264245747770) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012103) (lf 891789698409218060) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 8560090967907697573900) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 1044942872669356092) (lf 3359023) (lf 3359023))) (node (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1044940128051331110) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986913395) (lf 801722101559345172) (lf 7986913395) (lf 7986913395)) (node (lf 3318163) (lf 1099005866923688040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033517067) (lf 1134992876326379548) (lf 5033517067) (lf 5033517067)) (node (lf 134152768077972) (lf 8264979114614571089974) (lf 134152768077972) (lf 134152768077972)) (node (lf 12839492374438441861148) (lf 891820484734795844) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255332411) (lf 9002920926362240368678) (lf 8255332411) (lf 8255332411))) (node (node (lf 450583) (lf 1117015865977405536) (lf 450583) (lf 450583)) (node (lf 516143) (lf 1008926176720978010) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1044956072647655516) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 8117477217419641045042) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 136352864796792) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 1098955282677751820) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 990868890009960460) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 1062970465587003452) (lf 3506491) (lf 3506491))) (node (node (lf 1053944579064422538) (lf 1008892084881096732) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 118760074985514) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9002839851673342902292) (lf 2007157) (lf 2007157)) (lf 3260781))) (node (node (node (lf 95118293049483) (lf 1008913530592428078) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362543159) (lf 9298167919530025418806) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 1062972120760156228) (lf 778327) (lf 778327)) (node (lf 68727732019261) (lf 7231952432688632627242) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107127827) (lf 1134992877669023772) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 1080987063388209236) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 6124985642184786214924) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 945857082320977976) (lf 3252619) (lf 3252619))) (node (node (lf 532513) (lf 1135039057157390448) (lf 532513) (lf 532513)) (node (lf 1941645) (lf 882810540257738772) (lf 1941645) (lf 1941645)) (node (lf 7584210991) (lf 990910674673303564) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 8560235113882099269700) (lf 3293509) (lf 3293509))) (node (node (lf 11142328850567594852366) (lf 8264979109117012951084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 990896933328093234) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 8707745989688981749780) (lf 16712114405) (lf 16712114405)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 13423370275) (lf 1138821) (lf 1138821)) (node (lf 105564794618000) (lf 8265105209906579554348) (lf 105564794618000) (lf 105564794618000)) (node (lf 104576584825608357357895706) (lf 1004423675531460664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 8707854076080038838292) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 109964250579008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 109964048367680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1044946171204460618) (lf 942183) (lf 942183)) (node (lf 1153060609204256988) (lf 8707773023381373927466) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237020685) (lf 1080959577745129518) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 860280996711710732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 7231889365801174908940) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490077) (lf 1062968271664152632) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 8855256896282189807644) (lf 127005338427527) (lf 127005338427527)) (node (lf 16175079631) (lf 1062972117538930708) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 9002758786880050085908) (lf 132507192107241) (lf 132507192107241)) (node (lf 3424599) (lf 1098997069891141706) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 131954482741360) (lf 13355835527) (lf 13355835527)) (node (lf 16308986035) (lf 8043645202929371578414) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817045) (lf 14497079356) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 7748461264554416341030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 119859854393428) (lf 12013756563) (lf 12013756563)) (node (lf 35738221912093) (lf 981897981886939214) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 120960775348316) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 990889780730888242) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 109964048859200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668906181) (lf 1004418175020449804) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250187) (lf 7231952416195958210572) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 1044943972181000252) (lf 3162419) (lf 3162419))) (node (node (lf 90068884532266470469812234) (lf 927851484870721564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 860285396771553322) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 8117369114535909539860) (lf 8255332403) (lf 8255332403)) (node (lf 3473761) (lf 9003074085033454960744) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624254603) (lf 107213927120940) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 864791189650931766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 945863686705791044) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 8560280133385698639910) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 1117024662405972080) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1062972122370768988) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 990910677223440434) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 117657408553044) (lf 1564827) (lf 1564827)) (node (lf 1663173) (lf 1004393986301149204) (lf 1663173) (lf 1663173)) (node (lf 139104127639725) (lf 7305793435686459179020) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 1099008059235991612) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964941) (lf 9298140883638609985564) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 1044940128319766570) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 945837291111677972) (lf 66528306045013) (lf 66528306045013)) (lf 3285391))) (node (node (node (lf 10537279629) (lf 878307492667850806) (lf 10537279629) (lf 10537279629)) (node (lf 8120639543) (lf 864793388674187322) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 909835982755938374) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 8560118005998136262698) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 109962706681900) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 9298167937122211463254) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 666609714691473420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 1062950674377441336) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 7084324429206577840156) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 1004411578487455764) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194347) (lf 8560280119092047478796) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 1044953873959944260) (lf 3227975) (lf 3227975))) (node (node (lf 16040452267) (lf 7600923344060025405484) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509769) (lf 1062954527366152242) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147507) (lf 9002902902068126203924) (lf 8121147507) (lf 8121147507)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 107213927612460) (lf 1204359) (lf 1204359)) (node (lf 131954281660560) (lf 9298140892434703007788) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439131) (lf 1062950674377728056) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515448) (lf 9003074038853966594068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187981) (lf 119860190797914) (lf 1187981) (lf 1187981)) (node (lf 138001260109995) (lf 1135017070146060352) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1099000918181838922) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 1062968270724628522) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 864791193677463606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 1004400582834143244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 9002776796880513089548) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 9003002001051137835064) (lf 3440927) (lf 3440927))) (node (node (lf 126455515504774) (lf 837755298235498524) (lf 126455515504774) (lf 126455515504774)) (node (lf 1974497) (lf 860285396503117862) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 7231889370199221420052) (lf 16175177961) (lf 16175177961)) (node (lf 3440987) (lf 990910679370924114) (lf 3440987) (lf 3440987)))) (node (node (node (lf 891803995751956615) (lf 878297595318222876) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16443187379) (lf 1080973873409556526) (lf 16443187379) (lf 16443187379)) (node (lf 51133398294557) (lf 127550328660028) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812229816) (lf 882796790993616934) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 11658630518499585654812) (lf 1135020369217814606) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7315693637) (lf 127558315868264) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 7453367409167124955186) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 981890281547448384) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 990868890211549196) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 972878683977482252) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 1098989367538040892) (lf 3326259) (lf 3326259))) (node (node (lf 102815948431499) (lf 1080973872201596956) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 828743699323617300) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 13624500363) (lf 1135001672419213347) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1008916279908368438) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 122610043617348) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 6789203553321033809962) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 864776900026302492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705601568) (lf 1008919572671791182) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798663) (lf 1062977068226936936) (lf 7986798663) (lf 7986798663)) (node (lf 17249018081) (lf 8560280139982768406578) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 136349106503764) (lf 1826967) (lf 1826967)) (node (lf 14832722117) (lf 860285395295158292) (lf 14832722117) (lf 14832722117)) (node (lf 16980484325) (lf 8117450174931155845132) (lf 16980484325) (lf 16980484325)) (node (lf 3473729) (lf 7748542345840383574084) (lf 3473729) (lf 3473729))) (node (node (lf 15906218155) (lf 900815594528817196) (lf 15906218155) (lf 15906218155)) (node (lf 12618104422856248672278) (lf 1099000916034355242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724918087124272316500) (lf 1062930883168141332) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3482023))) (node (node (node (lf 11611119757) (lf 963877534855512118) (lf 11611119757) (lf 11611119757)) (node (lf 8120705081) (lf 109963645714490) (lf 8120705081) (lf 8120705081)) (node (lf 1585320401457348640) (lf 1044943972181205062) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672658288700) (lf 118758664798250) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 981879286431170604) (lf 12550627467) (lf 12550627467)) (node (lf 178126521409602) (lf 9298240000213807661152) (lf 178126521409602) (lf 178126521409602)) (node (lf 8121032807) (lf 8559955859918876213260) (lf 8121032807) (lf 8121032807)) (node (lf 3260685) (lf 8117450199120411656248) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880453062800) (lf 8264916049926136627228) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12322920488879339946054) (lf 945837291984273428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 9003056020057410568204) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 8707854102468317904964) (lf 3195211) (lf 3195211))) (node (node (lf 131403384971431) (lf 9298023798844391161900) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117015867454570696) (lf 105015708975160) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986896983) (lf 8707773011286746021908) (lf 7986896983) (lf 7986896983)) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 105562780491840) (lf 1597587) (lf 1597587)) (node (lf 63225878437907) (lf 9298239971626505338924) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855771) (lf 107764957872188) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456473) (lf 8560054953404329705510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422724115) (lf 138551888470140) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 1116998268757901376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 1004423677276291154) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 828760191998033970) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 1116992772810670134) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 76972189777932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 7453286323483111211020) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 891820483057057852) (lf 3162411) (lf 3162411))) (node (node (lf 7046897703) (lf 900825489059872796) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 882796792805621798) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 8560054943508725055508) (lf 17248952553) (lf 17248952553)) (node (lf 3178845) (lf 9003056058540317540434) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 1515669) (lf 9298086850338686091310) (lf 1515669) (lf 1515669)) (node (lf 68725987057693) (lf 129749620613180) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 1098969576328626214) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 1008926176385433690) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 136352864600148) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 134154915053631) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 8560172053591711318066) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 1135012668878323776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 1044957718492545036) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 9002839847275296391180) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 127557845188668) (lf 3522871) (lf 3522871))) (node (node (lf 837765199746654346) (lf 7896134290838605381660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327672045651) (lf 909820588183773226) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 972878684514353172) (lf 16846315731) (lf 16846315731)) (lf 3342691))) (node (node (node (lf 147336437276682) (lf 109964250431534) (lf 147336437276682) (lf 147336437276682)) (node (lf 9076653869361651925142) (lf 9298086854736732602422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 1044942872669577284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 7748434245155675324458) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1261038684136980500) (lf 981870490338148380) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 17248559265) (lf 9298167932724164952142) (lf 17248559265) (lf 17248559265)) (node (lf 16577798375) (lf 1099005867393450088) (lf 16577798375) (lf 16577798375)) (node (lf 17248821441) (lf 9003056040948131495986) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 1135026962529484890) (lf 1318945) (lf 1318945)) (node (lf 1941701) (lf 1004403881905946644) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 9002902897670079692812) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 8707773037675025088580) (lf 3178821) (lf 3178821))) (node (node (lf 1941677) (lf 9150404810258172526636) (lf 1941677) (lf 1941677)) (node (lf 119311441748119) (lf 882810542271004722) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114419) (lf 7748515297854340235284) (lf 16712114419) (lf 16712114419)) (lf 3228021))) (node (node (node (lf 9731956875) (lf 1135014320695902262) (lf 9731956875) (lf 9731956875)) (node (lf 136902151184567) (lf 981886979388637242) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305049) (lf 945866978798223434) (lf 15101305049) (lf 15101305049)) (node (lf 141304224719085) (lf 7453367404769078444074) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1135001673762045996) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 122605479125012) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044900) (lf 6789149493632830849036) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227925) (lf 972888582535069752) (lf 3227925) (lf 3227925))) (node (node (lf 1417349) (lf 6862972507520915324956) (lf 1417349) (lf 1417349)) (node (lf 16040714439) (lf 122610043224084) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 747678906030800916) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 9003074065242245660740) (lf 3342667) (lf 3342667))) (node (node (lf 16174669997) (lf 1080973873275338796) (lf 16174669997) (lf 16174669997)) (node (lf 1117015867454570696) (lf 1004410481391730744) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130775) (lf 8560235087493820203028) (lf 16712130775) (lf 16712130775)) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 16174817453) (lf 1008900880974118956) (lf 16174817453) (lf 16174817453)) (node (lf 67626072694859) (lf 118759604609080) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 1062968269248233492) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 981891933633462330) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487963) (lf 9298167921729048674362) (lf 33539064487963) (lf 33539064487963)) (node (lf 876645) (lf 990902975072010314) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 972888581595545642) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129505521685) (lf 963865987433283630) (lf 51129505521685) (lf 51129505521685)) (node (lf 1468229559387742274) (lf 1004384090159480844) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 136905372803273) (lf 8707610877302113878028) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 9002956965054864048184) (lf 3490073) (lf 3490073))) (node (node (lf 56628540203047) (lf 7084369465202851627036) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695889) (lf 1044957719029415956) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723052) (lf 8117315071340380995604) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424597) (lf 9003074066341757288518) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 117660831580246) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 900822191732899886) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 122609103093820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 9002812839971183280166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161191059) (lf 1080977173353726030) (lf 14161191059) (lf 14161191059)) (node (lf 33539064438813) (lf 9298167925027583557696) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1062972121699680338) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 891810587452342322) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 1008908580776837178) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107668906183) (lf 909804096918732812) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 8707664920497642422284) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 1062957271447273532) (lf 3457327) (lf 3457327))) (node (node (lf 32438747504683) (lf 8855301932278463594524) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 1062954526560845862) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 7231925398996240449556) (lf 8255348851) (lf 8255348851)) (node (lf 3375457) (lf 1099008065946943596) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 1135014318951071772) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 8855274924974350483510) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 1004411581708681284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255266875) (lf 9002956955159259398182) (lf 8255266875) (lf 8255266875))) (node (node (lf 712727) (lf 1135030264486920288) (lf 712727) (lf 712727)) (node (lf 1581247) (lf 1080987069293920352) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 1044956066809110620) (lf 2007269) (lf 2007269)) (node (lf 8657969217) (lf 9002920932959310135346) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 138551888052348) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 1099000914021089292) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 1044912086343712780) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522875) (lf 1098999263142838332) (lf 3522875) (lf 3522875))) (node (node (lf 1417261) (lf 1116978477548601372) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 990896932791222314) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867123) (lf 882786895388966932) (lf 68727597867123) (lf 68727597867123)) (lf 3309933))) (node (node (node (lf 10537246859) (lf 1080971124630487086) (lf 10537246859) (lf 10537246859)) (node (lf 4362543159) (lf 9298239977124063477814) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 1098986074036666436) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 7453313361573549899818) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 819749699845537836) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 1135030259721961556) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 6272559594774731063308) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 118759604322360) (lf 3260675) (lf 3260675))) (node (node (lf 794657) (lf 1135043455203901560) (lf 794657) (lf 794657)) (node (lf 15906611397) (lf 882786897200971796) (lf 15906611397) (lf 15906611397)) (node (lf 7449927759) (lf 1044953870201847820) (lf 7449927759) (lf 7449927759)) (node (lf 3342661) (lf 8707809066472044118084) (lf 3342661) (lf 3342661))) (node (node (lf 11142328850567594819598) (lf 8855274919476792344620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 1004423675128807474) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 9002893894868871446548) (lf 16980549861) (lf 16980549861)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 119859854393379) (lf 1204357) (lf 1204357)) (node (lf 131954281660588) (lf 8855401020266358947884) (lf 131954281660588) (lf 131954281660588)) (node (lf 104576584825607806998102042) (lf 1044940129259290680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440393833) (lf 9003001981259928535060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956877) (lf 107215269298240) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 1008916280579457088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1062960569982378058) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 9002920928561263624234) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 1116988374764159022) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 765688908842614796) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 7453250294686092181516) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522845) (lf 1098997068683182136) (lf 3522845) (lf 3522845))) (node (node (lf 127005875298439) (lf 9297978754052024352796) (lf 127005875298439) (lf 127005875298439)) (node (lf 1843401) (lf 1098983322371915796) (lf 1843401) (lf 1843401)) (node (lf 16175194345) (lf 6567806583544469602324) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 9003002010946742485066) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 136352529252472) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376620322962) (lf 9298023799943902789678) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057755) (lf 14496292924) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956054201) (lf 972878685722312742) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 123158389325908) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311917) (lf 1008919579651211342) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 122610312216668) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 1044932977064640562) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 927847086018904128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143177) (lf 118760074739724) (lf 15638143177) (lf 15638143177)) (node (lf 16846250155) (lf 7305739392490930634764) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 990902974870536252) (lf 3227955) (lf 3227955))) (node (node (lf 90068884532267569981440010) (lf 109961632448540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605092909203) (lf 860288695306485802) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 8560090972305744085012) (lf 7718199347) (lf 7718199347)) (lf 3490145))) (node (node (node (lf 11476787339) (lf 981891932693938220) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 945863680263340100) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 9003001991155533185062) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 783712106733486108) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1135039060915486832) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1098999263142838335) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 1044953872751984690) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 119856431841364) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 860280997248581652) (lf 1810635) (lf 1810635)) (node (lf 139104396091621) (lf 7453367388276404027404) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 7453376426261984362564) (lf 3375425) (lf 3375425))) (node (node (lf 59927477723149) (lf 9298167905236374257692) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509879364) (lf 1062954526829281322) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434676557187077582389332) (lf 118757188403220) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375473))) (node (node (node (lf 11611021453) (lf 109964250497078) (lf 11611021453) (lf 11611021453)) (node (lf 8120639543) (lf 9150449853951027707962) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 118760544133190) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 8707691958588081111082) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 927836090902626348) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 9298167939321234718810) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 1098979471933276216) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 900814493943431196) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 909808494965243924) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 8707854071681992327180) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 1062968272469459012) (lf 3293511) (lf 3293511))) (node (node (lf 11745419407) (lf 8265006130714777223212) (lf 11745419407) (lf 11745419407)) (node (lf 136904298930391) (lf 1062972119552196658) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147495) (lf 972888580119150612) (lf 8121147495) (lf 8121147495)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 107214061830190) (lf 1597575) (lf 1597575)) (node (lf 131954281644176) (lf 8855446056262632734764) (lf 131954281644176) (lf 131954281644176)) (node (lf 138003542139035) (lf 1062972119954849848) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417144) (lf 6789167522324991524902) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319057) (lf 123158725681248) (lf 1319057) (lf 1319057)) (node (lf 138001260044443) (lf 9298086860234290741312) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 118761350226002) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 1098997067743658026) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 100065222492214) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 860288693293219852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 6789203536828359393292) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079))) (node (node (lf 126456052375686) (lf 8855274910680699322396) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843345) (lf 860288695038050342) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 7453250299084138692628) (lf 16175177961) (lf 16175177961)) (node (lf 3473755) (lf 1062968273408983122) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 878301993364799516) (lf 1138699) (lf 1138699)) (node (lf 1466517) (lf 1117002670428586030) (lf 1466517) (lf 1466517)) (node (lf 68725718605853) (lf 127556167467068) (lf 68725718605853) (lf 68725718605853)) (node (lf 9187586568371679461560) (lf 118758396362790) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946329107) (lf 1008923977362178134) (lf 1946329107) (lf 1946329107)) (node (lf 11658900736126696767532) (lf 119860189937748) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7852564549) (lf 129756869156972) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 7748515314347014651954) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 1008911879311720512) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 1004423672578670604) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 8117396131735627300876) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 1044950569250865212) (lf 3359031) (lf 3359031))) (node (node (lf 129205167038635) (lf 1117002669220626460) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970752647314) (lf 882798991828877354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 7231952420594004721684) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 7453250302387237781643) (lf 1135001672419401772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 1080973873946427446) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 990899676537126980) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 801734196187250730) (lf 16846250203) (lf 16846250203))) (node (node (lf 188437) (lf 109961632940060) (lf 188437) (lf 188437)) (node (lf 11806492703664705568800) (lf 1135020364117213262) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 1062977062656868447) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 8707854092572713254962) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 138548129792084) (lf 1564815) (lf 1564815)) (node (lf 14832722061) (lf 801722103908155412) (lf 14832722061) (lf 14832722061)) (node (lf 139104127590573) (lf 8560172032700990390284) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 972888583340376132) (lf 3506497) (lf 3506497))) (node (node (lf 11611234445) (lf 6863008545114027376684) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248573974) (lf 860288695843356722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936101522781798484) (lf 1098959680723976212) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506545))) (node (node (node (lf 6346382602072256233604) (lf 981891933365026870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 991289) (lf 1008916280176803898) (lf 991289) (lf 991289)) (node (lf 12987084341976450695200) (lf 1062958370959122502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 990885382684377130) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1008900884195442732) (lf 14698111115) (lf 14698111115)) (node (lf 178127595151426) (lf 9298276029010826690656) (lf 178127595151426) (lf 178127595151426)) (node (lf 66528037642341) (lf 8707529812508821061644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 8560172056890246201400) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 8855211860285916020764) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1004418175557320724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 9003074034455920082956) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 9003002007648207601732) (lf 3244363) (lf 3244363))) (node (node (lf 8781505959233624260750) (lf 927851485944463404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159866687688) (lf 122607895019576) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575)) (lf 3391869)))) (node (node (node (node (lf 873778601320824964) (lf 107215269789760) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11289920815357227327522) (lf 9298276000423524368428) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407790235) (lf 107758515421244) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 8707628905994274553894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 113262784577614) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 1135012667535818816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 1044950575089516626) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 972878686527619122) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 1135007171320184886) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 122604942229516) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 7748434228663000907788) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 909834881834975292) (lf 3244331) (lf 3244331))) (node (node (lf 860199) (lf 7600923335263932383260) (lf 860199) (lf 860199)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974505) (lf 8707628896098669903892) (lf 1974505) (lf 1974505)) (node (lf 3244381) (lf 1062970472834891868) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 2007225) (lf 7084387493895012302902) (lf 2007225) (lf 2007225)) (node (lf 68725718556701) (lf 129757338239036) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615731) (lf 7748515307749944885286) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 1080983770423492698) (lf 10537312389) (lf 10537312389)) (node (lf 532543) (lf 981902379933450326) (lf 532543) (lf 532543)) (node (lf 1908965) (lf 134154915668084) (lf 1908965) (lf 1908965)) (node (lf 8658034801) (lf 8707746006181656166450) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 13422952532) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 1062954524816015372) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 882782497342455820) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 129756868476988) (lf 3359035) (lf 3359035))) (node (node (lf 1053944579064430763) (lf 8043708243428550230044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132995624981) (lf 909832139498405930) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 8117396136133673811988) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 147337511018506) (lf 927848737299611694) (lf 147337511018506) (lf 147337511018506)) (node (lf 9076653869361651826838) (lf 1080963973643927606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1044957722250641476) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 972875387455815722) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1008892088102420508) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 9298276019115222040654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 1099008064269221996) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 9003074055346641010738) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 1080987065535823968) (lf 270365) (lf 270365)) (node (lf 1613965) (lf 105013293056020) (lf 1613965) (lf 1613965)) (node (lf 7584211051) (lf 8560199054298754662412) (lf 7584211051) (lf 7584211051)) (node (lf 3195205) (lf 9002920942854914785348) (lf 3195205) (lf 3195205))) (node (node (lf 15906218125) (lf 9297978762848117375020) (lf 15906218125) (lf 15906218125)) (node (lf 119311441649815) (lf 1004410480989077554) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549875) (lf 972885281584218132) (lf 16980549875) (lf 16980549875)) (lf 3277173))) (node (node (node (lf 9731956871) (lf 109964250529850) (lf 9731956871) (lf 9731956871)) (node (lf 16711688377) (lf 1008908577555513402) (lf 16711688377) (lf 16711688377)) (node (lf 17248821465) (lf 1004418179181199434) (lf 17248821465) (lf 17248821465)) (node (lf 141304224719069) (lf 972885283060613162) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 837765197866680366) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 14497079391) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 747674507984289804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 9002920936257845018680) (lf 3277077) (lf 3277077))) (node (node (lf 1876141) (lf 7084333436405832597532) (lf 1876141) (lf 1876141)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 7231871355800711905300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 972892981521170502) (lf 3359055) (lf 3359055))) (node (node (lf 12953444497) (lf 1117002670294368300) (lf 12953444497) (lf 12953444497)) (node (lf 136354476007624) (lf 1004413779926663224) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712130743) (lf 8707809040083765051412) (lf 16712130743) (lf 16712130743)) (lf 3539325))))) (node (node (node (node (node (lf 1161964990027153418) (lf 3506559) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 16174653585) (lf 1080958476085788716) (lf 16174653585) (lf 16174653585)) (node (lf 50033349713947) (lf 122610043519032) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 1098997066267262996) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1008913531397734458) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232307) (lf 9298276008120105762874) (lf 67624059232307) (lf 67624059232307)) (node (lf 942181) (lf 1004423676739420234) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 8117477213021594533930) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537319477261) (lf 981880385942798382) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736550504854511682) (lf 860278797688422412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063176) (lf 9002758782482003574796) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 990910677626093624) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 900819991501651996) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932169) (lf 1062954525352886292) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200723048) (lf 8560036929110215540756) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359063) (lf 8117513259410799607882) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 119859854835802) (lf 1613957) (lf 1613957)) (node (lf 16308953267) (lf 900825490267832366) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 115455096930364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641107641) (lf 828753594928267302) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 9298239982621621616704) (lf 68723570860077) (lf 68723570860077)) (node (lf 1089999768121016514) (lf 1099000918718709842) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2056431) (lf 909824986230259762) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1116994971833925690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564270277) (lf 945860934504169484) (lf 14564270277) (lf 14564270277)) (node (lf 16040943819) (lf 9002812825677532119052) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1098986069003108412) (lf 3506479) (lf 3506479))) (node (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 1098983323579875366) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 9003056064037875679324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10403029131) (lf 878301994438541356) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 9297996782744185028662) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441811996) (lf 909834883244310596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8255135803) (lf 1044953871946678310) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1117024662070427760) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 1117015866312949856) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 1044957723861254236) (lf 1876165) (lf 1876165)) (node (lf 8657838145) (lf 972892980178993202) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 113259362025550) (lf 1269911) (lf 1269911)) (node (lf 15772246155) (lf 860278798225293332) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 1062926485121630220) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277117) (lf 1062977062656868412) (lf 3277117) (lf 3277117))) (node (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 990885382885965866) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415253) (lf 891794094777925652) (lf 68727329415253) (lf 68727329415253)) (lf 3342701))) (node (node (node (lf 11610988683) (lf 1135014320159031342) (lf 11610988683) (lf 11610988683)) (node (lf 66524816023607) (lf 9298276005921082507318) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 1098986069003329604) (lf 1843423) (lf 1843423)) (node (lf 70926889558077) (lf 972878685990748202) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361555) (lf 837764098355052588) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1135043453861691476) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 6567707499954620760076) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 990893079265771576) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 6715389547731715719196) (lf 6510092321) (lf 6510092321)) (node (lf 14832672909) (lf 1004410478975811604) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 1062968268711362572) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439))) (node (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 1044940128856637490) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863588) (lf 8560181044298291658772) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 138551552344099) (lf 1597573) (lf 1597573)) (node (lf 131953073684624) (lf 8265123224305089069100) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733439179) (lf 1044957721445335096) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 8707908119275567382548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187983) (lf 1116999922857476160) (lf 1187983) (lf 1187983)) (node (lf 94905178124557991190806554) (lf 1080973874617516096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942115) (lf 1062972121162809418) (lf 942115) (lf 942115)) (node (lf 1056863) (lf 990910676686569514) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 1135002773273673774) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 1004396184787566604) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 972870987395973132) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359007) (lf 8560280143281303289912) (lf 3359007) (lf 3359007))) (node (node (lf 100067236438150) (lf 7084387479601361141788) (lf 100067236438150) (lf 100067236438150)) (node (lf 1974473) (lf 1099000914557960212) (lf 1974473) (lf 1974473)) (node (lf 16175194345) (lf 6789167512429386874900) (lf 16175194345) (lf 16175194345)) (node (lf 3359067) (lf 9003056054142271029322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 138551552508028) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 927851486078681134) (lf 1515699) (lf 1515699)) (node (lf 53332555816989) (lf 120952655151164) (lf 53332555816989) (lf 53332555816989)) (node (lf 136904835801273) (lf 8707691956389057855526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161436819) (lf 131954482479188) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 1080977173689270350) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 127557845901416) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 1062947375842558002) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489035404) (lf 105562780631104) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1044953874296258756) (lf 118756651819020) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 7453313345080875483148) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 1044946171204288572) (lf 3277107) (lf 3277107))) (node (node (lf 102816082665643) (lf 981894680399265820) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 1004403883382341674) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 8707664924895688933396) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 1004418178778546244) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 8707908129171172032550) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 819740903752515612) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 963883575726997582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 1098999263142862940) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 1062968271261499442) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 123154966773844) (lf 1237135) (lf 1237135)) (node (lf 1941707) (lf 765693306889125908) (lf 1941707) (lf 1941707)) (node (lf 16980517101) (lf 7748515293456293724172) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 972886384317087812) (lf 3408193) (lf 3408193))) (node (node (lf 1417387) (lf 9298239962830412316700) (lf 1417387) (lf 1417387)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 990873288056471572) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441009))) (node (node (node (lf 95118293049477) (lf 927848737836482614) (lf 95118293049477) (lf 95118293049477)) (node (lf 532537) (lf 9298023806540972556346) (lf 532537) (lf 532537)) (node (lf 1843297) (lf 990900776048754758) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 9002839863767970807850) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 94567664353324) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9298276025712291807322) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 7748299120674179547148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 7748515317645549535288) (lf 3178765) (lf 3178765))) (node (node (lf 12953329809) (lf 7600833263271384809500) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 1004413777510744084) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 9003001976861882023948) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 1098997069488488516) (lf 3342663) (lf 3342663))) (node (node (lf 16040452263) (lf 8855301941074556616748) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043081) (lf 1098983324385181746) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147479) (lf 8117477200926966628372) (lf 8121147479) (lf 8121147479)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 107214598701110) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1098983324787834936) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 765703200144965670) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 131954818703472) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 981890277923520576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 122610043732050) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 9003001993354556440618) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 1008906381753581622) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 1004403881369075724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 801717703512834060) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 9003056044246666379320) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531652230) (lf 9150422815860589019164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1974417) (lf 105014501015590) (lf 1974417) (lf 1974417)) (node (lf 1974509) (lf 972870987932844052) (lf 1974509) (lf 1974509)) (node (lf 3490139) (lf 1098997070428012626) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006739467) (lf 878304192388087836) (lf 1006739467) (lf 1006739467)) (node (lf 2007219) (lf 1135017068938100782) (lf 2007219) (lf 2007219)) (node (lf 68725987057749) (lf 129749620351036) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302006923448) (lf 1044926379994873894) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5704491029) (lf 1080981571400237142) (lf 5704491029) (lf 5704491029)) (node (lf 11658900736126696767516) (lf 123158724870228) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15906709733) (lf 129756868477023) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 972885283597484082) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 1080969473349779520) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 1044940126306500620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68726792478765) (lf 8560117989505461846028) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424567) (lf 1098993765584617532) (lf 3424567) (lf 3424567))) (node (node (lf 102816082649227) (lf 1135017067730141212) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 1004410480452206634) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 7453313349478921994260) (lf 16577880275) (lf 16577880275)) (lf 3260771))) (node (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1117002670965456950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1004423676336767044) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 7231925411090868355114) (lf 16846250171) (lf 16846250171))) (node (node (lf 270357) (lf 85771571331100) (lf 270357) (lf 270357)) (node (lf 12953526433) (lf 8265105228598277226574) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 1099005865245966440) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 9003001997752602951730) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 1008923973939626070) (lf 1826959) (lf 1826959)) (node (lf 15906463885) (lf 1004400583371014164) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 8707745985290935238668) (lf 16980484269) (lf 16980484269)) (node (lf 3522881) (lf 8117477227315245695044) (lf 3522881) (lf 3522881))) (node (node (lf 15906218155) (lf 7084369473998944649260) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748167) (lf 105015306321970) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250566740) (lf 7305793440084505690132) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3539313))) (node (node (node (lf 5301723147) (lf 1008913531129298998) (lf 5301723147) (lf 5301723147)) (node (lf 12953526455) (lf 1080973874214862906) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 1098987168514957382) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 1044928579018129450) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 1080958478233501740) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139394) (lf 9298276037806919712880) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584161893) (lf 9002677717688710758412) (lf 7584161893) (lf 7584161893)) (node (lf 3326221) (lf 9002893914660080746552) (lf 3326221) (lf 3326221))) (node (node (lf 352291) (lf 9150359765465805717532) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 118760074805268) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 6567788569145960087572) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 8707908145663846449220) (lf 3260747) (lf 3260747))) (node (node (lf 12953444525) (lf 109962706190380) (lf 12953444525) (lf 12953444525)) (node (lf 136354476007638) (lf 882810542673657912) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130803) (lf 972892978165727252) (lf 16712130803) (lf 16712130803)) (lf 3416479)))) (node (node (node (node (lf 10000375941) (lf 13423370384) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158002606098) (lf 7084369475098456277038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 122608700391484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 6789203551122010554406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026797) (lf 8265123235300205346880) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 1044957723190165586) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 8560118010396182773810) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 864793392700719162) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147973) (lf 882810539720867852) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 972875385442549772) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 118760409694268) (lf 3309867) (lf 3309867))) (node (node (lf 860217) (lf 864776895999770652) (lf 860217) (lf 860217)) (node (lf 63228026200147) (lf 990883183862710310) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105585) (lf 9002776801278559600660) (lf 2105585) (lf 2105585)) (node (lf 3277149) (lf 1098999269853921372) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 16443187349) (lf 900822192269770806) (lf 16443187349) (lf 16443187349)) (node (lf 12839492374438441861204) (lf 134148203995196) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 972885282792177702) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 1008923977697722454) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 134154915053663) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 9002893911361545863218) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 123158725263456) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1062926485121916940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 909804095509331980) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 134154915053628) (lf 3391803) (lf 3391803))) (node (node (lf 1053937981860438154) (lf 8265069172313467502620) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327135158341) (lf 909820589593149482) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 8560117993903508357140) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 1206988891270258698) (lf 107214061338670) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653868811560468630) (lf 1116992771199762486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1062957277017636932) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 9002812842170206535722) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 1080949682140479516) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 1008926169741606996) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 1099008059235991647) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 882806686598266936) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 1117015862554853472) (lf 4362346525) (lf 4362346525)) (node (lf 1941725) (lf 81370236289044) (lf 1941725) (lf 1941725)) (node (lf 7584211047) (lf 9002920912068589207564) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 972892981386952772) (lf 3227973) (lf 3227973))) (node (node (lf 1433647) (lf 7084387488397454164012) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 1004418177570586674) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 8117450179329202356244) (lf 139104933028069) (lf 139104933028069)) (lf 3309941))) (node (node (node (lf 11745239183) (lf 927848738104918074) (lf 11745239183) (lf 11745239183)) (node (lf 136352328261814) (lf 1135009369000935482) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272225) (lf 118760813355082) (lf 15101272225) (lf 15101272225)) (node (lf 139104664527069) (lf 8117450191423830261802) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025429) (lf 109962840899630) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 127558314950719) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7231871351402665394188) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 972892980581646392) (lf 3293461) (lf 3293461))) (node (node (lf 15302230148) (lf 900815593455075356) (lf 15302230148) (lf 15302230148)) (node (lf 1695945) (lf 1004423673115541524) (lf 1695945) (lf 1695945)) (node (lf 70926084186217) (lf 7453232284685629177876) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490127) (lf 990910678565617734) (lf 3490127) (lf 3490127))) (node (node (lf 16174817455) (lf 1135017068803883052) (lf 16174817455) (lf 16174817455)) (node (lf 1794139) (lf 945860937456959544) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 9002956945263654748180) (lf 16577880279) (lf 16577880279)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 16174817425) (lf 1135001672419541036) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961242) (lf 990893079467360312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 8560280123490093989908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 67624059232299) (lf 927851487286640704) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 1044946177043005514) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 8560199070791429079082) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 1008901983707070510) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 747674510333100044) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 6789167508031340363788) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 1044953873154637880) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181585) (lf 1062930883168428052) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200706664) (lf 8707610881700160389140) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3408215) (lf 1044953874362597450) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 123158389719136) (lf 11208351879) (lf 11208351879)) (node (lf 12550824083) (lf 7896071250339426730030) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 122609640030268) (lf 1810525) (lf 1810525)) (node (lf 141303956185305) (lf 7231952430489609371686) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 117660831105108) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 113263120121934) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 120960776134748) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 118759201669170) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 1135009370343440442) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012101) (lf 945832893937762316) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 828739301277106188) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 909835981346619452) (lf 3522863) (lf 3522863))) (node (node (lf 90068884478223274941366282) (lf 9298023790048298139676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 972875385979420692) (lf 7852679219) (lf 7852679219)) (node (lf 3440993) (lf 9003074078436385194076) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476770955) (lf 109964250415148) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 900825490804703286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 1004413780731969604) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 1062968270456193062) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 1135039060579942512) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1135030264822464608) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1062970465587028060) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 8707809056576439468082) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1008919575893114958) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 747678908379611156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 1098955282677465100) (lf 16980484331) (lf 16980484331)) (node (lf 3326269) (lf 1099005860212703292) (lf 3326269) (lf 3326269))) (node (node (lf 59927477723179) (lf 8265123215508996046876) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 1004423674591936554) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 909808493555843092) (lf 68727597867093) (lf 68727597867093)) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 878304194132918326) (lf 95118293082253) (lf 95118293082253)) (node (lf 466999) (lf 900825491073138746) (lf 466999) (lf 466999)) (node (lf 1827035) (lf 1099000917779185732) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 8117396148228301717546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 864785696119324716) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6789068428839538032652) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 1044936275599523896) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 6862963500321660567580) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 891794096455729172) (lf 15906414733) (lf 15906414733)) (node (lf 110620845065368920025317422) (lf 1098997065730392076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211591) (lf 990910678431400004) (lf 3211591) (lf 3211591))) (node (node (lf 11745452175) (lf 900825490133614636) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 1044957721042681906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8707754996888236507156) (lf 2023543) (lf 2023543)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 107212853870620) (lf 1138823) (lf 1138823)) (node (lf 1080969475363537040) (lf 8855419034664868462636) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 138003542139091) (lf 1062954527768805432) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 9003056024455457079316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 13423370324) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 1117002671636545600) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1098989367538212938) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 1044953872215113770) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 837769595913191478) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 860285394758287372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449416) (lf 8560054939110678544396) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408159) (lf 8707854095871248138296) (lf 3408159) (lf 3408159))) (node (node (lf 126456052433063) (lf 900822190524940316) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646737) (lf 860280998456541222) (lf 1646737) (lf 1646737)) (node (lf 1974511) (lf 765693304540315668) (lf 1974511) (lf 1974511)) (node (lf 3391835) (lf 9003074068540780544074) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 878296495806578716) (lf 13356032135) (lf 13356032135)) (node (lf 12416606357) (lf 1008916279371497518) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605909) (lf 122610311200828) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 9002839861568947552294) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 138551552344148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570745373) (lf 1117005970708299854) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 127557845188703) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 1098976173398392882) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 963875883037933632) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 122610043158540) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 7748461250260765179916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 1062960569982206012) (lf 3309875) (lf 3309875))) (node (node (lf 129204361732267) (lf 1008916278163537948) (lf 129204361732267) (lf 129204361732267)) (node (lf 981902380672499858) (lf 105014769451050) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 1080971124496269356) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 9298023804341949300790) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 118760409915460) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 9003056034351061729318) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 837755302262030364) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 981897974504915022) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 1099000919389798492) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 1098997068280528946) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 131951059927124) (lf 1564823) (lf 1564823)) (node (lf 1663117) (lf 1004396185324437524) (lf 1663117) (lf 1663117)) (node (lf 16175177901) (lf 972885281047347212) (lf 16175177901) (lf 16175177901)) (node (lf 3440961) (lf 8707755023276515573828) (lf 3440961) (lf 3440961))) (node (node (lf 11611234445) (lf 9298275991627431346204) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248672326) (lf 1098983323848310826) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936103172250681428) (lf 1044916484390223892) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3457393))) (node (node (node (lf 11610988677) (lf 107214598209590) (lf 11610988677) (lf 11610988677)) (node (lf 8120705081) (lf 927851486883987514) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088922204) (lf 1004423676470984774) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792889672658419804) (lf 909820588183748650) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 963864887921655852) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 972858892767887372) (lf 7584161895) (lf 7584161895)) (node (lf 3244301) (lf 972885284000137272) (lf 3244301) (lf 3244301))) (node (node (lf 15101075617) (lf 8043555121041219354652) (lf 15101075617) (lf 15101075617)) (node (lf 43435743043599) (lf 945860935041040404) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 8707908114877520871436) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 8560280149878373056580) (lf 3162443) (lf 3162443))) (node (node (lf 16040452239) (lf 9150449846254446313516) (lf 16040452239) (lf 16040452239)) (node (lf 136904298930377) (lf 1099000916571226162) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147447) (lf 8560199058696801173524) (lf 8121147447) (lf 8121147447)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 105562780467235) (lf 1597579) (lf 1597579)) (node (lf 63225878470707) (lf 9150666019036560490540) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 1099000916973879352) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554777) (lf 7453250308979743342630) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1812111379) (lf 136352865214584) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 1008911876090396736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 990907373118521426) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 8707908131370195288106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 1080963975791640630) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 105012756185100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 7231925394598193938444) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 9003074058645175894072) (lf 3424553) (lf 3424553))) (node (node (lf 466983) (lf 9297996768450533867548) (lf 466983) (lf 466983)) (node (lf 1080987069697294480) (lf 882810541465698342) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952553) (lf 8117333085738890510356) (lf 17248952553) (lf 17248952553)) (node (lf 3539291) (lf 9003002015344788996178) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1812045835) (lf 107212853379100) (lf 1812045835) (lf 1812045835)) (node (lf 16443138197) (lf 9150512897748741242926) (lf 16443138197) (lf 16443138197)) (node (lf 53332555767837) (lf 129755190755388) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445854496202495295672) (lf 1062940778772791334) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1243039678521843730) (lf 1135024766928781398) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11658900734477227884572) (lf 131954818023508) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443580645) (lf 129757339123820) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 8117450195821876772914) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 1116998270368809024) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 1044912086343999500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 8707691942095406694412) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 120960775323708) (lf 3506487) (lf 3506487))) (node (node (lf 129205167055019) (lf 927827290783072284) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 891817740988891178) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243)) (lf 3309923))) (node (node (node (lf 24740957888523) (lf 878301994572759086) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076653869361651925158) (lf 1135017069474971702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1044942878508122180) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 7453286339975785627690) (lf 16846119099) (lf 16846119099))) (node (node (lf 466965) (lf 963856091828633628) (lf 466965) (lf 466965)) (node (lf 17248559289) (lf 8265123242996786741326) (lf 17248559289) (lf 17248559289)) (node (lf 16040927463) (lf 1099005860212703327) (lf 16040927463) (lf 16040927463)) (node (lf 17248952513) (lf 8707908135768241799218) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 1008926172962881626) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 860288693830090772) (lf 1810629) (lf 1810629)) (node (lf 9298240007368016167084) (lf 9002893890470824935436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 8560199085085080240196) (lf 3547567) (lf 3547567))) (node (node (lf 1417357) (lf 8855256905078282829868) (lf 1417357) (lf 1417357)) (node (lf 135804250415315) (lf 122607492366386) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028083) (lf 7453367392674450538516) (lf 139104933028083) (lf 139104933028083)) (lf 3178869))) (node (node (node (lf 5301985295) (lf 1080971125167358006) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 1135017069743407162) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 1099000917913403462) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067245789) (lf 1062942977796046890) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 1116987275252531244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221260487139394) (lf 105012756471820) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8121098345) (lf 6272640659568023879692) (lf 8121098345) (lf 8121098345)) (node (lf 3178773) (lf 972886383511781432) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 9297933718055750565916) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 118757188689940) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 6789149498030877360148) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 9003056050843736145988) (lf 3293515) (lf 3293515))) (node (node (lf 11745468561) (lf 1008916279237279788) (lf 11745468561) (lf 11745468561)) (node (lf 136354006221000) (lf 882806688410271800) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791)) (lf 3441021)))) (node (node (node (node (lf 1155205) (lf 113262785069134) (lf 1155205) (lf 1155205)) (node (lf 11289920815357025861650) (lf 9297978763947629002798) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 108864469516348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 801731997163995174) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 981897981551394894) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 9298140903429819285568) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1062964973599031378) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 9002839868166017318962) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 109963646206010) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270279) (lf 882782499154460684) (lf 14564270279) (lf 14564270279)) (node (lf 16846266603) (lf 8117369110137863028748) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 990899676335603772) (lf 3326251) (lf 3326251))) (node (node (lf 162734700691494) (lf 8043645193033766928412) (lf 162734700691494) (lf 162734700691494)) (node (lf 50033618214931) (lf 1004423674323501094) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 6789203541226405904404) (lf 1990771) (lf 1990771)) (node (lf 3293533) (lf 1062977069904658536) (lf 3293533) (lf 3293533)))) (node (node (node (lf 5033287691) (lf 1080971123422527516) (lf 5033287691) (lf 5033287691)) (node (lf 2007189) (lf 7600896327959819272246) (lf 2007189) (lf 2007189)) (node (lf 12839366271999406669852) (lf 134155384815676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 9002893904764476096550) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1135024767264325718) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 134155385634932) (lf 1941733) (lf 1941733)) (node (lf 8658034753) (lf 8707755013380910923826) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 131954818285680) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 1098983321835044876) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 118756651532300) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 1044956066809086012) (lf 3440955) (lf 3440955))) (node (node (lf 1053944578930204810) (lf 981870486714220572) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 46734814781461) (lf 1004418177033715754) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 8707691946493453205524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244397))) (node (node (node (lf 147337511141389) (lf 981891932828155950) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515577) (lf 8855446061760190873654) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1062957271447494724) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 828755793951522858) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 1116978479159509020) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1135026961187029076) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1099008066416705644) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 891813885987225656) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 1135030261064368224) (lf 6509830173) (lf 6509830173)) (node (lf 1810573) (lf 122605479100436) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 9002956940865608237068) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741))) (node (node (lf 61026049777679) (lf 900822191598682156) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 118760075051058) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 8560172037099036901396) (lf 16980582645) (lf 16980582645)) (lf 3342709))) (node (node (node (lf 13892722831) (lf 107214866645050) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 118760812568650) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345131228) (lf 9002893906963499352106) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069845) (lf 927837190414254126) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757849154) (lf 860268902083624972) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136905372803301) (lf 972868788372684812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 8117513249515194957880) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 1044940126843371540) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 7748380189865518874644) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162451) (lf 1098997069622706246) (lf 3162451) (lf 3162451))) (node (node (lf 16174669969) (lf 8265069181109560524844) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 990910675210174484) (lf 16577880247) (lf 16577880247)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x429622e86c508e5427e14f909ea147428c1e083bd1bb5428e6fa83c91eb938ee1368e3aa143192c22886829c77099c52343b185da0ec26c0ce3d079236026bfd0a11afe0f2471d50a187820ef46bd509f886e426a84cc4dd1f9e001c0c94f6181ba04427afc3c11ebd1e1e1e483c11ec104c635e846121320e6c3c6878f0ffe1fd43d1878708e604c41e8509d8d7a10dc845815f0f5e0444385c7570e15426e0b28a6aa133038c322839b080d425e326829688ef117423b509588d211941f8509389ba142a848c1e5039a064400781b8a11f15ac2b484a4a11b1e9c3f2c7e70fc9422e22e815f086e11ca844c4dd0a0d421e25f81d902f9410e2629042a10b382c7b983bf1f2d0ec62de83b0934b27944d28995053a25d2841c0e700c2048a840c4690c020c241f2507f9b12390c1df8e3ea0fb2e3465283bf18cd3cd66e98f35077e3c921d8c0ad07612236136888c94d71174362847320260b424f2ca6b13de0a7c4f241db803e076c0be507b893a004c0c94299858a0a6283cc5170072123c0d387b90e3f1d2438f4a4d84da099c526507781460eca83ac46908ca0fd20dac22b003606d4839c0f1053541c62338469075941be27284e10d6141b60d68296843b05dc10e4a6b85460aa4535506b85da028c1d850698c9a0a62833c51702ea071c37247658d921d9216dc6cd05b5419617683b0a0c713740c7506182ce115c830429b858a0a6a830c0e90251417e2968051037d41762ba857109490bc616f82f0a0b705d401c81a8a0b30cb41bc8318a09b07248264fb79f6e0cb282bc4ad05e941567ed86eca0a71a8c34c8634a0a31ad4338504f82ea01040d442f789620bda826c4b10a2e0b7c0ba803903521c6417b47618f421d8237ec7a10df9412e2cc858d0d61412613985d0a08f0b7c0848ffd0dba41163b186ff8e921bfa821c02502f9410624c849b0cb13eee2738fbaa07f0b0c36c816f05b540f63668684a0771ae41674fd5895e3f5281cd02f0d8e1ac281bc61b0c521ac281ac041034d1ca63f68728a06702b41da4247857e091a802c2bb2009407e25d900783a64022390c2bb0d82401c80f874b08eb1ffc390410f88ba11d408790318f4a1c1e3fa8706a00317bc800502f8c92191c252502985860b6a813c64b08a21a12812c5610b09407e2b0818103c5404e3a987ab8f5a1eaa808c4bb2017075c804c01f02f9401e15f8261200b05941695001857e06042b081e3026e09223dfc2c50caa1d962b486b0825b119c16286570d6104ae095813b02591b9624790290a811b761e48637813202da179c2f3200d0ace13f82cb05650bce3b28ef905c6130c25384c5097e3bbc78482f30eb21b743d8863702f6066c71586e520023bdc26587bf204d400624b8491005e3eda3dfc493092205d40bb8e651d3607940dd8221031d1b967858497092a169481290128dc34074698463789863c2c3b28ef905c6131477784a7097e3c2417986370ebe1b943ed875d0dc21efc28a82331dc636e433483c9203d18de2628eef0eca3be417184a7097e3c2417987590dba1ec42618f0b0922300474d900d02ee169c81384cb099a3bdc7dd8e2a8c6718dc34d86328ecb1d9416f90008ecb1d94800c3491ddd1d968008497092640243ac86dd0eca40148088346a00b0d2c2618f0b200a40243ae86e10f36402c6dc834d07fa3c147858f090cce110c084834f1a61402e1a58f0509863c2c80290090ebe1b943ed84c31e16129c25f8f090cce08cc2e985a71d3540161e483c3077a36e47828efd01464012804c4a705e5400625384c51dde3ffc804875d0dc21efc0248d3100a2399480584c31e16145c800502d8cce1502815cfdd0eb140062539000a00b125c24a83bd200940a63de87ed0f61409e1718515091d40962d285a71dfa02b474d50238cce0f1c2e950218a2e072429e501f8a7613dc2ea501d83963b8a80dc2f32033150480bc75d202b1f843df501387623bf2801c6690ba51c668018718a0230dac1bb87bb1ded403e37287db0ba5403630280cf04b1402e0e49009897e3c22803c4bb1e0d401677e840d07651dbe3b790038fda1d62800c5410cd23b8a7ffc2df05e53ff625983c905ed3fee1e0809b016d3fe630280cf07c53fde0af813908e61c343ff87a28df71f2437d4ff58c2a187c35847e98e061eb43f44ff3857e03042f782490c261ccc3ff87e29fe3011c0394fef865614147f6c6190c4e1ac22a1c4dd049614fe01581928907150c241853e9fd714542a04fe99ba608ec6d842fb85ce0ca417d4fc583ae3f127f3c655052d3f9602381e503793f8e050809f02ad1a26235857706f51a1e34386990d111dae3d0876a9f8f3f1c38c4fe18d2e16143fe87ff0f953f7e3f6876e9fbb1b743b24fdb8fda1c627ecc5170a2a39e23c0c6e50f011eee26583008dbf1b7c3dd4fd7814602f27eac6690a813f4e00a80bc9fa31644284472d8dca1cb23b3c6df0ecd3f3e25d817c9f9b0b9c17d4fcb864214227e4c5410ede3f1e3f687bc9f8b07646aa47778b361422374c6e90eed3f0e395871b8fc21c6a7e0c0c9019a006a7dfc0cb018e006a7dec64b01d610827ddc02f03253ee639d87ff0fe10b4615d82d09f6f0c5c1be83189f6b04f40a281289f671a7c34e82e905d60dea7d8c4ab0c1e172a7d7c13f028e04a27d6c3c3076e3c0a7d5c165059d) (q (ReplayFast.packedGroup 6 0x88e7df801b044609628a9c43308622b8a8a8c26b018217bc124514f82160434677496f92de2844216897692df10ac21c896ea18f13dc863514d819e0f9a8a5c5ed0c21029e05580a702ad452616280e902ad0d06074829a8107020c1a050db82ca068c14e864501c6436c145873d0e99451e29181bca28b059486d514381d241a2889c14721620a6a287c4b305ea1d7c3ae87c9202a172c24585a10b4615043da91128a1b1434248850ea28306b414d46eb88ba030c3758476900f057c403513f8c7a19ca89ec4352277058c81a5139819e0f9281ad0c1206a19c239cc7390d2d40ee35b903aa26f0bb4175841ea26b03a40934343868603cc2115133818a17cc7d551318e16044a3fdc0dd0c7e1fec089512f8e021c32896c4cd1fed44ae3858670a2530074039512780b6449637a87628dcf1b9c38e51238caa06cc14d51219e7a372c1e48f1ca23f40d4860511d8e021d3c169511b892606f2324c649037d1e3e3c787a48f0b1e143d18476a2070374881511981ca039c00d5103854e440a88bc0eb0251428685081270b6241aa127c157049e07ca88ac17f04b5444e3e58582a2231a6c3518684a21f1bd43e2510d80e21554095823f0d0d442e2fe86b086e715941b945b78b6e1ac20f0c56503c1442686e8752a1df0ab487751078d6e4302535c2ad14d5441606e91038c7e0a2a880c523037543fe2608fcc8e931d2420350fda19a160a87dc1af0a5d43e67df825a86eb01dc1ba4a6b82ba10e453550f78cae109287ac0b501b143ce2f980c507a51fee339870b8e161fea204c0e3081143c626e8190a1df1ae416850ed81d6108a875c55f06e50c5e2738316a1d318f420443418682014a873c33f21cb03d432b84228d1702d408845878d560f922c0c5870d161602871c15d21c31b0c16850df8346078286ec7ab08ed436e36282d0a1b343342c250d7896e142a86ac7cf0b09434e06e8112a1a30bd483f85d4a19f1d543ea50cda18611da865c7030ea5432606f863d0736101a863c55f0b09431686090c38f561f4a85cc56503c541e63c0875ea0db18f4203503ba18219cc81ac7db0f4940b60059064a0471d84389501b8e3e1c52800c7b50f451bae37587a29fef1b9c3894ff3896a141a7d5c1390f71293625990b4911b12d484448078d6e10e486048058e861eba401c17520f1200622e8ff68fff0b7c80d41318bda04c2087c15f021d1ff6134900088e71af423947f584d63fca3f9c4af20451fbe257902c8fdb0b1485c47658c921d923f3c27311191f86164906c8fa309cc52647bb857640ea3d6c2df05ed1e8628d90348f2b0b843dd42d385760b4a0f0c2c103c106a60ba81a8835705d40d541a782ea069a19ec2e306790c0e170830284930afc12441e38582078a19cc2e30671087e0bb821e843705dc10d475785763eaa167c2bb059d0b3615d82cc874b0b941d242ff85c20bfa180c2e106010c16170830487470b941d1440988be10221b9c46306e51c463ab87108eab1d5c3aa47438eae1d0a39cc7570e711c9e3ab872682731eb409c47098f5a1c223bec7ad0ef91d263d687948e071eb438140058e9200123a3c7490e8d1bd63a486f48e631d2439846e78f421b9a3cfc7a10f3d1bce3d086f28f9f1f443e747238fa21c8a3c1c7e70f051e263f387888fb71fd43f9478f8fea1e3a39ec7f50e791ed63ff87b48dd71ffc375478d8ffe1e323c2c7ff0f091dee3ff877a8e771ffc39d47338ffe1cca3e4c7c90fb51e763e4879c8e8b1f243a2479b8fc21e6a3b9c7e10ee51bbe3f086ee8acf1fbc2b347b18fda1ec236dc7ed0db51dfe3f6877e8d2f201c34b47c790021a5a3dcc8050d2d1ede40186968f6b1ff434b45678f8e159a247c7b5091d1ece3d9848e8f631ec424747158f72123a389c7b7091d04e638981388e231c5409c470d8e2204e2375c70d0271001637580048dcf1b9c00246e38dc6001236dc6db00090a3615e828c85130af4144428b857a0a2a205c45f0815101e22f8406879f11841e743d188c20f421e9c46107a50dc6231837086eb118c1ba433785c60cda19dc2e306750cd61718334874f0b941d350c188ba11ca237c45d08dd11c622e8470a14b05948525097858a425a16dc2c305b541a61629068a0c301a4830507785da41da802c6c52009413e28d904ea06716f48194ffd85be3ff217dc4b905f53f9e1628fe69f7b11447de41f3859207ca1bdc46b06f51076233841c868f0bac1a34257858e095a12dc2c704b50976163825c875b0bb41d64297858a0a5a14ac2c505290ed617683b4875f0bb41d7431785d20c5a1f3c46907cd0f9623483e487c711a41f14255858e095212cc2c704b10c661748318862b0ba418a431185d20c42189c2e906250ece17683b287bf11a41ef43e188d20f8223fc46508fd109623384248843119c210441f88ce107a211c46708450216174808483b712fc0ed507185da41c27fcc4691ff14036163900ca17f03643d387018fce1c0285ecfbb03261374196470f8e1e04e285dc0b7208a0bd238bc7e70e2d1e2e3d6878a8e6b1f9c39a50b9835a0a5285bc0e9024542d62e890b385ea41fe3b087dc9aff35fc83f50b183ce42be02581bca15b1bf43ee454b8a8a152c25250ab805e0cb2042c02f09ce0c62040c0850102006a17ac2df05e942a6006849702f9429e24e80130321) (ReplayFast.packedGroup 6 0x1abc16185c104321c9c5c28b3b193e0f2404d85a5045a303c61b901103ae18bc4f28cd08e4f08cc0ed8727045a2c4a393c14102922c5c09181d904be170416286a10d5e0b0c3938b350c5e183c4d2472785920b0c39349e58c1e27942e890ad016d086610c8b1c95ef2bdc25584b318ae404458e4af795ee12b411a8b3f2022335257bc23518c529ce3b08ffc94df0bd480b853c93bb145c2a082a7209d06961e085a52005060e10b8173058a0b1c16189d513ba060c0d287b0947b081428449678c1e17420e7c1cf12cd288e16482c304211c8628b87ee8dbf0ffc19d44f98a2e14545e49199190d0986262900a8433076c62e421789f209848c9821903ae0b141648261058e063c24c818d001e07045d8919303b20b141648261058e063c24c818d001e07045d78b09233e2ea40bb9189176e0b848c38bc90386131c35486a1028205245e584a906ae0d245e1868502522eec086866d0a2a265c4c582170dc9143e8b9871d0de645d210cc17504c2464c0e182c9058e063c263818d000e467c8c4850f0dbe421c3908579040a0e345118a3d050230dc60f8b170952145c17080390a7a08643de4a3d858a247a511c6a90d4205040a48a3c8e4309848cf86a90d4205040a482c9058608441c7838307261c845118a3d97b22c3c5ea8be906ae1a140948be1021a19b44da4a2382ea0b2413082c7031e131c8c48281186e307c58b84a90a2e0b8401c919b0dda086636d82190f611c8616282c705920b0c5338a3d144629cc53a8a6f00ee1c8236fc26103ae464a287c2612326461c62b91a704c2467c8c38be52326070c16482c7031a001c8438cd1186645cc38e86f306ae45d40868cc089f3461c13082ef09f246948c98fff230a467c0e181d903ae1d645e48be519a230cc59a8fdb22e513e613082c5058e0b242568fff0ec61bd40c6818f000e003c24884990382464c843900b038613e436f919b167615ec2be819d04c2464c16482c7031e12448058fff0ec61bd40e1919b162e0634003908716762d443048b1315ee09848c981c3057208e411d8aff167e0f24334850e8dbf12b47ff87630dea2c245d7805f033a041c5d58239169513e6130919303860b24163818d000e421c162818f0932003c0e084ad1ffe1d7480a84f917962ebc0ce8483175619a411d8bce89f30b2413082c7031e131c2568fff0eb61b7c27c860904e62d46130919303860b24163818f0922402c0c68007210e467c7ff87591fb646dc8dc8b5104722f4c5f89173181d2d465c28b5b22e62d428dccaff04722c4a8dbc17504c2464c0e1919f1ffe1d8c37a82df236e0264002803916260b1c161827ca36f2c3c5ea810722e946d61408bb0a367188c28251b18ed61c4a8d7c51b2036413a8d6c7191ffd464e16382c923260b1c164818d2357001c0be51a783ae2cd28c2c1cd058a0b1c16481bb230a06e28d2d1a518ae12cc66a823b234d46a60ea917ca34f469462b84b319aa302c11f80d716fd469625684ab18c608fc11d8b6101ae2fd28d1c09d0db51fa63f480d88cfb12f433e85e4a3431f242e8519f858a0b1c164818d002208ac8cec49b031d466e01c805aa3330b1416491978a5a01440e051958f161ee28c9c491031d464628b87b0a30f461c130518f858e0b0c3e8518d8a360ce286ed0dd0e6d462e23180770271462616382c909ce00bc0ca5187858e0b2483151858932003c0ca518387aa0fca8c0c5df07f545e62658304a2e3010428d833a974b00ec02e4ba388f20fca53ec29f055a29f25d0c3290a192e5e26587b0972b16c42f24b93858a0b1c5c8c0ad0b7a08aa5c7c47907f51c9e2c9820a85f7008c17d46978e4e1a5a130d18104c12d16261817c960b19a450d4967858a0b248b846fb837606e4249800902f9098658286fb172645e4162814102920b1c1618b95171e098411f8b450246041c4b2896712d2099415089a50bbe25da130d179160a2e545c786fb172605040a482c705862e445a28123020e2594130896897232e948bc8b05171e1bec5c986a10d5e00845cb8ba10c5e183c5c84b97a2f23f3a5c7c1cb038a2e3a5c8c2c7058627bc13189d88df745e411d822d04722e545d28b91168a460458286fb20862e5a37dc1070b4e026416f83c90dba1bdc37d87290ebe087c17b8281171f2e8c8be8b8ea30345e416482c322ff0244104517d858a0b24880517982f6402c8bc50498b4e0264133821d0e521f5c8245179a2f22d1458281790d520b1435081410292421c0e68ba3172a048c5c7810722fe45f45c9823b045a2e943408b910cd20a044cb517f972a2e8c35482c50d420b0c4c68281172208d45d286810cd2269a8bec261172a1aa416286a1058e260414082a11722262c8bdc2350d0145e60bc86a9058a1a8416382c3047e08e41198ba517262e445ca9087039a2e8c3408b8f0cd20a04522826114d945de1338a4ea2eb00e402e51738502145c82d5171808e06e28b7c4cb060545b61ea906aa2d7169c2e845bb857a18fc3da45b78b7616da8b4c63f0ce50dce03b8372a2cf01a40b38128a2cb058c06c87010f4e11da8b1c0f50cae108281ac6b7206901ee368863080f301e403d801aa2c3037431f8288a2bf180c12e515d8be60314124515b855e068c8825159818617b41e851578e6a1cfa3fdc2a70ff545563d387a90fca1f3c30986930afd))) (q (q (ReplayFast.packedGroup 6 0xef45fd8fb10cd2308a5b6c003074e2b343c88b550a2a00ec62b8357160a1d0c254846508ce3ffc5b4c7630eba1bd480a805d0a8203e48c34b058e8612a4353869f0d5a311c6218c4d05c608fc63385a516d208e45fc862f0c1e1a045828c1c96d3073460e8bb50cd2419a5aac239047e1a7c356862f18262d260a8869f02861ab4119902904b21f423c8cacd074e1a7c3568791047e08e43179075196d1e46001835703961d0c25483a718ae08fc11c8c1d184e30fc5f98fff0b4a0ef4307879095f3070c8214acd86ba000a4dfcca50c1e2ffa4dcc523037d1ba6010908688b7059436282d3202642921e7d1251ffd0e9e00183a700062db43a1805508ca050c0a58467095a3ffc1ae8b89079e196c200c12308b10f3e3ae9015095a3fac0e58b5e874f0d5c5b240038e8626fc1d38b7d16da000c5c68b7d16ca01540a1814b024a0f3c5c68b7d16ca0f0c2338ab3071e252a1e7cacd078612ac17a875f0f921d647ee82e315f211a422d846707fe10045b982ed20662d540bb85a70dd2182c30687b10a320cc43dc878b13720c041e749b988ca11a42358ad5085a26e2566c46908d613342658b49010a2da2374c5a70b9619ac5af4003971a1d0c5bc84ab0dd22dcc2d283b9064a2b345b484cb00052b36234846b0622131c001c00306b214545c446e988d2119c83883af092a002c8db43a7959a26fc65883a718ae287c65f86a70d3e119c64a83b907fe0d6433f91bb196d0e9e50f8c8080070ffc17186df0eea1ba43c0871300060e9a621c46908d613342658b9b010a310a658c0550042421c1b44c7788d211ac5d3808518ed2b364df8ccf0e8601545668369193b287c6554acd959a0d6462a4acd993a315c64c85a518b612ac642803b05c60ef417a87590efe1ec45668aff18dd2b3662b8c9905c611a4235839f06622b3264ec17718df08cc5f14c5b88d211ac26684cb173e021463749bf847e26fa1cfc39f0db52f9e2918556937f312402a81430296119c5be8b6d024a2dcc1ff8be7137e0edc5b28a1f16f12f9e5f38b7c981b19b45af4be7821a2d7a5c1d175224a1eb2524c26704da29223a1ccb10e86119423483f50c4a30345f380d717052f9e11f874295fb16948568ffa8e871d0c57e8c5a943f11942348a1e95fb11942348cb1143f0c941f9474399b245343a1479782c61af4860908d0c251d0e8018cd90e8616945264791a3421d7a3a1ccc519b212cc17a875f0f921d64394876315fa11a422d8467193a0bb48198be7234e16a62d386ff09660b7c36e80990ba617440ad80df0b52087c10e8433080e0a9c06087910f2e1cd43a1871122a2287c8824cc599b212cc17a875f0f921d8c37f87590e520b7c57e846908ce470464e82ed20662f9c0bb85a7238a331462b8b830dba02642e8815b01fe08748e384390ba5471e232846908b6119c2358ae715ae03148ac80750f121c328e2ccd90ebe1f243b186ff0966471432d846908ce0bb48198be708ca315c22c8b8301f21b728e2ccd908d2119c176903317ce169c23285cb0c120fd465850038c12400a8e1c0c302c61adc85f90c0a383336425982f50eb21dfc2d283a701362e0c57f8be70d3e1ab46589075045e18ba8dfc7810ebe1eb28dec493037d45361e483bd229a2e0a8ddc66715bd46e601191b7864a3f32807d00f0ebd469e62b8b828e43072439051a5893e0ed28cfc46508ce271456f842d15c5464e233846b231301442968346a30f196c22c5185801e01ca8a6cc57193901d603a86daa1ab11a42338c14a15b42b42e95003a0ea32c20f0c07703c13f262a6839699b70d843424cc182be327e64d90c096732ce41694c9ba186161259cd0d50ea12c5e58b8b38990f1d847ff4c5788d2119c60f4c498b6241c258bcb1b095a067458b8b14983f028c1d74b17847208ec1168b0316862c441e485a701320bd43ac87630ebe1ca437f8b16982b0bb48194bfd938a2fc621589be97d3195c07a829a94df14542588a6e8b5316a431f821e862f00bc18b4be188ba10d42e38473211a18425eac6cf0c691b7e01d86de97a7087c7e18b6e9797192c20e4bc38936064a5dbc03b00b52ea6075842497170fec2fc83f2970b00ec28a8338834b069408387dd0dfa3fea5b7c5170392416a5abc64d0d012d4623c8fa69697178c3404b3f8c0a453259dc03b0a2a3f2419c4b25836203c414a4b178f922c3e10f86dd16130a9c2e94aff813a16ac1d34af7a3161ee2541c001043d2a0628b854094e72a04541842d132d29a610f87310e2926060c08980948b1afc1694a1f82e600f400249e58926269624f85e48e4f0b1416382c31476291415689808def0a9c53442198db61bda0c1c21904662bdc5c9822d0e4e060c5fa8b5717fa26945f841838e4e08b410c823504662bdc5c9821702e6060c58e8c4916c230640e782e50b4a06945d887d70a2e1ec4266901118ad060e10b817305be060c5b78aff16b616941de81cf0cd22d2c2e985170fae1ec480884cd16fd060e16f86a10a621aa434082c70d5e279453985a51612073c808862f179230cc0e38669034a075c50f87d71436060c13289da96132c5c4d2c9a50349287e16382c9058628ac1318a1e94e7326c8088b2493cb066410b49a594e61f72393c22d046a08cc5c580d71829086611a8219167e076c66d421984662bdc5c982c50d42) (ReplayFast.packedGroup 6 0x1eea800c0df226244fa7f2c62d0a192d2e352869d16953ef609981109f6300bc0c84fab9bbe2d7c7074cdf8bde03047d54cd98d7a33160b18476997f001c8c24ca382c2328a65bcfdb0f4132c685290130ead328e36291090ead32563229000991b00540394c818336361a63dc0a7076931de2bf86130fca1f3210cc219016d31be0b3812298c3169c04c821e98b7026410e4c51801e06f21b3c2e506cd2bf61e08afc988f0b8c8d7450f8396143a375c1630dd5200e0e48802988712c43ff4aed87762bb24b3c03912cd2f863598be0834b12bc0d24c138d6e44f25a1c15f168530362588fea98130b048c54bfd838e45ca5fdc42d22a52fce21890c888e711742394bbf83922efa5f7c2a921c52fae153916097b705748774bd185be415a3d0c1750f411d5e3628756979b119c7de4bc3895a3ffa5dfc0390a2e069a5dac60522712eb626b84d90d61091e2f78246974f06b45f44b9f81d610825cdc145027a04925c4c44f07652db6014815696bf0f0c1e48e0696ab09dc0c7446b845e049a03fc46b00fe055a5a7c16101b12d0e21690c0965310dc6ff4b158ade1292588c16f0db211fa50fc047037d1e1634e86a50cfd18de0b490288c4b1af48a5421d8b4e0872200c6bd02c61e148ac4365820e30ba001c4eb05ee000c06b823b1809000e00184eb05ee100450f823f09d60bdc23284690286052c11d83f50bbe0d94093819d08ca119c5f98c09021616ae5fe89c080072cbc31b8003095a13ac17b840101360bd43ac87630e521bfc2d5823517ae2ca458845ab813616ac133821c8007189431b8b2f095a13ac58a80030802026c17a87630dfe2fcc594c107016d18de5978c49165213ac00184ad08020bd43b186ff046a309c5ee81070c6d2cbe261900a96071d647ff4a7388d2119c83883af092a002c7e64401880213ac5978b4301621194234846714e62d3c1e4907d174e32fc1d78b0320e12d3e232846908ce2e6c62683af20e23144581c01109362c0a539c15108d21ab42338a73173631341769033075e41c412c8011178529ce1e48a73197d2d0e5978c49047606745ff4b2f88020efc1e08c67143f08ec0ce8bf888030d5c50f8401189232ac1e38cbe880332ac1dd8c9486cb11940a1814b08ce0d942004b1b8d02116258bc4c5004a46da586c31b072d2c0e0c9827707e92bb6085866b15f92b9617a87590e5202648a8821c94e71a7c23284690d5a18bc1fa49bf808e06f2312c62520e90bde17b835f00062c0c11c869f0d5a08fc3179075165d1e460ba84a923210bde353869f05ee1a143c882f7137e08fc5398cdf16aa333a539ca730cce19ac61d4a739992286e3348c2e937f1e4417b80030e861a7c3568a73047e08e431789bf166633246678c090c1e286c572900b09263f945e381c7185d2b9660481510d5a096c5cf8a65048a31ba4dfc69f0d5a08fc11c862f0e8611945868aed18ae2c5c58d89bf15e610a45724b1b87fe1d0c58d834f19212c6e30783b915c92c5e5ff834f07fe2fea576c14304721a7c814823f08ce2bb454f8c57137e09bc60b83b915bd2c3623281430296119c5a18b150252183c5798aed085a273a539c6a708ca050c0a5846703ae0734599829b161a04a458d8a73050208cc5884b05991a0ffc651479196fa0bdc5c48b17171a199c353869f0cfe000c581801f160a2df45c480031606050c0a5812716be1e440e38b4f01223fc23c8c46508ce1e444bb4b1780062c0c00f84c302fa2c1600181d716050bde00182f703b62c0a1b3c09d0b5629a217bc4bf00420bdc0ea817c85ef0bdc58b8b6d02961a9c14d87430d3e1ab411f8233047218bc3418367161a2c6c5a18b11160a2c525b6c36716652c5e0a586a705361d0c34f86ad176a315460e823f046608e4633862f0d062f6c5fc8b058cd60a043078a8485ef076c58b400380060d3417b4967838a0e9e086805c85ef000c3a1896705ee2c148c98b4f09520d445b283a71ffd2c163a1896705ee000c8c98b4f16fa2c1428b81c9095230343ff4b698866172e21c8adc85ef259c001834b05ed0e9e28b81c900720e9a17bc3490e8612a48c98bad16d22f1c5da82df18ae2efc1db82f70ebe1f245b685a50b952db68c9823f17a1172e33385ca96d30d243a18c5716d22db411f8c6696db1d0c1a48c5716d22fac2548b6d179a08fc65285ab04662fba5f5c743099a132c11f8c76979b0b7c28b81c902ea1ecc3d886e50dde1d648ba843b05ed2da628b817509522f3416f8b6918b632641de85a520460bda5e6c517039205d42548c4d18862f3462a4bad86921d0c254919318ae08fc5d68bb5189a310c62a8c6702ea072428b8bcd85ca199c2d286e4975b464c5e68bd10c1e08e45d64bcd839212a4566cacd1ffd2db611f8cce96d30b7c1e18721202e0bda5aac66d187d259e3a18b8912ce12ac11f8cde92cf1d0c0018b89232601544b38fff18c20d446648bcd0d4e1a7c23281430296119c11f8cdf0cfe08cc14d8c3b02522fac140866b14e5259e5c48c5719461d7c3e48b5506a2332411f823919be304c2d283b912cd2d565c48c6118ae328c11f8cdf0b4a0ef411c90b50c1e304a582c34916c92b363b186f523351e4650a842d14210e9e232846716d1000e00183a7159a1e443a18b550952315c1ab8b05047e3ffc5b6875f18f632443e482390b4a)) (q (ReplayFast.packedGroup 6 0x3ee4145526b8b5e16b4358466f8c7a10bc33750b9817202ec0404c0580ee42e2600cc051802055a27fc6c309fd49a62fb85f5094947c62a491f0a4cf1b4c13d86368a971b3c2a585f50bae18ba932c5ed0c25498e06185ed0d7e0b4c3a787010f121f945a79159078218421e9c0c307a549868669024a197432c904525f89fa1404817525d8d8e19fa92dc6930b0949661389004a4af17e41f25255878e3ff43cd8442a4a712e47e6525189c61ac2927cbad0a0949362628fcc805300a4189469788c60b042b2869703c5269625e89a50aad492e2d883aca493126c2824f999f323dda923c4910932155a922c147024d490e2aa8686a48304fc0a3806718de47a405d8078a47f147c2ab523d8f5633623fac1810fe943662b086bb09ee058c86c510982ca1b14884523b82c20b4a27fc165221113ee27f84fb205d48e60018742a40312d424c851f206e141a660c6c1198146ce26b91b2a0e71b0435b8aa4826310a409841b1836241ca8f3c6bd23cd2a8635d8aa0a25f09ac89743758aca0dd28c2c64b2309415e30290569f63139c7d8439f85c20e7a534c17714d127760e389dc849f0b24127510d88ae44327dbd2011f6d41669009058a41f483c88252178b12485a918c2f5243b10f43cdc79b0eb935361e08d4c9f333e641df8e0ea3ff12cc1e490d0a38b12fc0be4b4b8b1e2d2a63bc5ef09ee31da867c15d219d2d2e1c98b4aa2f70e3c1fd4b4ba3fe0804352869d071e48c45a586811f7a177c8c091c522f61a9434e868103ee48728bdc6ab22f6095c3e89214a43b4874270802b2471471691891c489c313840c752398d5608d412c4a4b84ce292a91bc51b20361e82862c6c1218a160a867d0cf241148d61109096a4670d5c19652318aaa47fa905cb3f07e947fe90591c5244242a48ff522f89ae48b625d8508a457279c22d89f6859f02d416751ffa3fe082a726c19d032e3932914ce2d03363c4a90cc4bb239545ee352869d22f54716352869d238911c60af80b508e1482e90592210a3a1a9434e820b0aea15441ae868321524862913ce2503363b9a905c35d2415489623c8682a1c3433c870522387260fea867d0cf21c54636020918ca44305b416d4db79b6637041de8db6a43f0ef4526521d89c20642781d21d07920efc781521d9dea0f04776521b8b4a174a90cc5db0949485e26b84b50a11327e3608c9ea42b38ac0cd8f068a4f12a42588f6883e307c4293521387922932906c5a50b9947b62de91ec94cf48344cc89e70546299a8f1c16123c54846352869d0d09483e3608c9aa41b4834154829f13bd48364b5829d131d43f6360816321f9478e0b191e2a407029c1d74993a40625cc14e89929bef37dc1de8ddca4171a9434e823b0d05482636182d28e0709c438150e38d86160a861d0e321861602884d1092009451636090fc965302d4594501382ca1b1423b90132289481e2ef862ea40b177c318520385520a7c4f151dba12e476c834520185d20b9c19646738c7e0374339470b8c7a037c21984068ce71c2c33951ff8d4a1a743408b4b0bb64172402c807100a440a8fed1f7127147ee2e38435206947e61ec80d08d1710ec34551f7a3ee2344153891c992b325488151e78d7e479a8fbc2a1055a233a5a8cb511f45267e215899ea3eb059423b51f38aaa40f28f8c553094947be3ed866ea3db02b41d94449889219fa8efc22123be0a628f5c13d04b547a605c8122a3cf1acc551511f8872447a550c6bd0d7e2a82146c80505192ace21684371565479626f8310953f269c2168a9ea35f46ec8d751e382b6268282cd05909be0cb2293c527037947860268156a3bf051412c51cd801206f23f1c26b0fc545a605a843b0d6e4732609c63f054a304a434c27110d1427613887ba992b3ee48b44471886e11c25a1c45d192a2d0a400c42d01be2002434c2a9016a10c416747e99e7611e47a047e38d66056c05a85c70fd11cde00f8ff08e6702d484e470384d621a2123c2470e6e1ccc3d587030fc611cc06c83c70c2147760c0915c9f7b135c28442cf82b63ef416747bb816a0584156843b0f763ef63a787530e021c247de47e9818217bc3f440cb84b2095c0658190a3b703c40de51d9863e0f9a8ebc0c1217d47560b18be0a3a714742ab51d181d2473e1108298a39b056c86087a70f4a1c043838fbd9f7a03628e5c4d70a0d2c5678584791e2115ce2b98b14a39325cc1568a18a38f1acc2e38610a38b08ec34051c1803a02f28ddc2ed05d20f7a8dbc2ed0b7a1292426c84d094942fe0b180b5217e422a8d7cfc107c9469e07583b2a34311342115191830235fa89ec3e5227a0f7a385c70b02211c3e39e870ea23f447c8b4518b855a25c28c2c45121d91fa63f4861081130054008808888e342fc2385173844240328b0c0cf04b9031606283d0a2a709e43174739857e17cc39c915ca29b0e6c1e8407f82ce01fa8a5c439055a32c263bc6bb18ed44f606483b2a2730884834410f8266043a898c22120d2051412e512f8182091a869c15f0546434a892c423083a03bc83250dd8d7a43721e9c5ed07a543760b190dca20b1b0423b50ef81820362871c6c108dd437686e9150a1933f8c06850b58bde09ac30950a5a25e0362846c66d0cd23c4283ec65d0f6941d626a8304a0cf03d407683b2a0af033c12d503387d618d2801c15d055a) (ReplayFast.packedGroup 6 0x130c2f24363838e15047e3904e848b0374153811282a710cc800414180e204a204ec09d099e2f7a04ec09d163a085c0a786a902a61a840a08149058e1abc1618c2907a608fc11c8cbb180218c412285d106c632cc34086690805174610b81410292053c0a983d30472300412286af0d4208fc3188cbb18521aa416382c3194e1a0c335840394ca09bc52743d385722dd4614809d163a05040a48b2b0246041c1e9904303b232ec61482170d521a8416382c919661a04334898b030225fa1e9cb7518522cac08381410292048c10b814f02a60b1c161823b180209141368982874f00ec1d3409d899e2f7c2018b7507a6015404e8cb323522f04162814102920b246148123020e0a044c08978899f053c0a986a10282052416386af058608d41168c010c621f42201c3d3013a32cc8d48bc1185207141198bdf0502085c0a782c502a605040a482c70472300412281d913a50f4e04e8cb303b62caa1cfc0950765073e1e182f4813b027465d81cf046a2f7a0e7c1cf05730b241618b60839f2cac0e78bc1013a32ec15c8c29020e08fc5ba42b98a1e30a20e7c09d197608fc61482c9058a465c63e8b750132073c16f821702e62cac0e5803b020e060e02e86db0dd9027604e83bd19262e4c5ef83c916ea0f0c65385c10a62085c0a786a902a61a840a081490d0230a40c18b2b039e04845e08239050230041228726830702741de8c93185219a45c98bdf0962072c0c18c7d23322f045408fc717f9060e61481cb0cd21454621409d89620b7c16282c903062f048cb8c7d0a2a073c59587ad00761d643b1875f1fbe1f2419d809d16ea1dfc28a821702e62bec15c84d317be2e4c64985a501360e9490d8403073e1ec42e885ed07a6198c267919489a705cc04c86da813b085c0b98afb057208cc5ef85a70f62134c2678005013a03842e885d30d66197433387490f71060e599818319252cce5c98bdf0b4e12c416f821716662cac8088cad099a1e44826c75905e92cce5c98bdf209a0a04614418383062f7c2d3809d0f5a145c25882df042e05cc3ac87b1099a32b48088b331655060e17782df042e05cc1198b9303062dd464980390f5a026c964c6db0eb1442e234910aa58f09d40c952c58b6e08aa961c1eb03214b0635d874f0ea21f943e7925ba4b6184a95dc2bf01821c4295ac68306ba1a028f8c1970336184a8f0c64d207946d69238ff2a30b1b4c8bfc16d2051455e36992b4a23b49d431990d7871a0fca628c18f031a126462850d58da618da813d15704910d56075918508a2409c1aa8128a19317043414f9388ae1a1a7bfc4570255012e0dc804b23c13dee13a90569e9b169c140821a9e07177c3194db784f217ec31a4ccf881e0eb2664cf031b6d32ae8f68b3e993b0e6c8ac4c9982c24472642d0c902ad318e25884ad09663ea262eceef1dfa0efc6dc4c198932124c2834bf59ef63d325ecc4990926141236acbb51f62415a2b6c2c90daa15b43584bd38bf609625d8d11902452c7658e8c9896c3075c8bf4b1d85860b245fa8bd904722d8404c823b18c6169c58e820984160e541044981842e0b141638980963b2fd45ec81d9039a075c60c8c5d17622f4c58e4bf5990a08b45fa4c9997ea065c10b4c19839a46d460c4c858466035c5b04c55820e0172624c6f50f8a3f52617c62321ad2f8e7018f6b077e3e4a5e3d1f10d01286e0108fce86cb286c1b282f7193a315495d83bf2582333a5bec175166700e436d4a1b993a31541b28743095a3ffc50d819b2471286e66790d50ebe1f241b28743193a3154256846508d2174430483f519550d9664e8c5518922f8c6429193069e2f1c5998039069a332425887ad0392145c1b2875d16fa405411f85411436333a5f1cc9d18aa3124232846920222ccc01d836516fa08fc66784b321aa0bd43af87c90ba21824655832b07e10d9662482df1efe2f8c6678ffd0ec61bfc1b280b697c73dfc11a8be3185e05dc083821898934aec667823f18922df41df8c98a583312464c524d804a493295fc1731fed4aee1e483bd25762df295ed1271ffd4aee62b8c989eff026c04c8f7ea1ab169c2d28f7f97c6435464c4f7b9efe0ef47bd52b982d2049a81ac43902be40d295bc5f907bd4ad613d9028a5670b242ba86b0a563059c033812881df03cc0774b5d985a306c1e28b5ca55f08d414c52ad84ea40fa955c0f50cae0a62895c43b22561a2a954c4b70bc903be077801aa54f05341f350f781ea43da952c45f08ba2b72329c64f0ca61292951c0231f9941e625990789fa700247e952a188c61174568529f83ee3ec294ec01f00e54a6e1e18ca8a53304243ba92978f3a10fa94ad28125271dbc7ff433d88c6117c020851b067949ee941927b250d4a4600880bca51f45b4650528d88be1174227845515814a2e1ea83aca503118c22f9280a5130f0c943c45f08ba4a1a83cc3bd05ea41e41d1c45f08c216941d1528588be11841de85a5250a1eb2943c66708794a1683c83a2a507118c22f8515066945e6231846122f14a0601d8336a4ff042421f527d866e49ee7ef8798a487115c921514783aa451a93cc515067549de2af8437198148de0ba9236a4e70b1c2fd86b0805f00bc93952758bf218ba939c4e7062949c630083e4a4df1264249850a8b6b16e42da86b08bfb17f435885b907cd49b626e81929f73)))) (q (q (ReplayFast.packedGroup 6 0xb3e35f8271059d190641582e905da229a103d31d10560ba417688c1040e22b445f88bb026210a445a8b3f10ee190423787a70f461cd43f284750c862314431856511460df444a46438bde09946588611053a0a7c2e0884f248620fa320c2e905da04c445a8b3f10ee17bc322845d085213ce15e92e6840f23044158207115222e4279889f07062092279c45d22f60af417482ed0abe2d0c23a87b50c72190432184f31076057c06e908b0f5e427c462885f00ee1bac95d88b089e7157c405865b109647d43d787550f521f3c0b282dd05a245142c2829d09da13cc372484b88ae231440d885f23e601dc86f884a9687157c3d187cb211620ec41292dd25c1081e1038827071e224a062c39b0189081e460882b25b60e0c103855f0ac2226c42d813108522314436826508b5081e460882b05d20bb464d8207114f17b42f788a6840f0af45a1883708ae081a64dc8c1105610a427b8c9aa5b7191422f82bd1056208409892db0bde4c843da87a319b14c862af8561103e46a4409531f8abe1594431517b85d20bb42f685ef1161225e2f8916e905720ac44b917b0a4d4c761c683fb0a4d4c6e1c683fa912f0e2c44b488985d20bac17686a30d4a2222811c4ad17a2132c8115319a5ae206a976c2e905da17b4976531785d60bb43da85bb0c7a4c1a44ac8950ffa21aa98ac6d70c6d400e1ca882691670ba417685ed0bde22ca7b0c271200522761538f6090db0ba4176886d167e227296dc2e905da4b6a989c0e120d9189635e82e905da184431292ed8bde4bb241cc2e905da17b42f78838a6230a5414b813b0d3240a257bc56515ed4c3e92c881aa61b01c409548b191622cfc43951efa3de1e92985c64d0d054c2615d82c1118a2182983c8b921ee2212979c55f0ac222848d48860a5c7158445151378bf618c2893c14b0d6128f617382ed147a449c1dd83c51eb928f617382eb05da376c6f58df51bfe0ffc1db8a3ca0f716541094fc38bf6095a7c3c8c510b938f613b9088996f0a0410f8fc3209d2f2e0748294947b0bac17688a9179644dc871841d115e04ec34c847f259d216680a8c0c9013466c25883ce8fab33fc0e58e328a4f1f5442c8809092e0b7400682e905da402c84390a90386073451e8527196e38f477e8ef71a623c2473284cb00722f0c3ac83a10f2138f611c823b25e6223a65bcb33111d149e17382eb033a065c7478f871f3e39142938fff214e1d640ee8cb690b31f5417388591dde06747b48a3d2151216624b82e7093a207442c8277112e142c7b484f7040b225410290a890b30b9c435907b1c7a06049718858947b125c24e8a3d10394c162588ffea60712c4980c1c90a7b14f496ad0171ffd481635186990c61204636392048fab0e2c17482e7065a166c96a88110faa22fc41492ff84024bee40d92f98d8a47d43d7875504da40123eac2e905ce0cb427592d510224be497d820103ee206c43086c3204a1f543aa92fd82c209b490452fb904e4be63608cc50d820ba4173832d09d61ea43e785850abe0e3c1be881e90230e3c40852d583860ba4173832d0b360e3c10992d504194bde1ff9170a5eb0e3c10952f385ce0bb4978d0a31eda38141df8f94a5df1a8c34052ed90f22cfc45b52eb840242a2974c2bf0582215a953c56519812226953837a9037206c1c78888a5cf1ee4972c7ab08dd2fce21c815f0d6e2fcc3c790c097170fcc5c583e6918b2314971c1f721514b8617382eb00d2115c1b44891849a064a43dc2eb05da21ec87b8890a5bf0ba417680c1018622ce43a8b3f11654b762988582a5b7205459f8822a5b304ec8144c9b993611ba462d2d51035230696c88c10d82231296cc6bb0d7a22fa96bc16905b54b560fa90a8907320cc59f8838a5a709ec81f4bcb85d60bb45e552d18abe4512967d2cf087610e445552cf906e10d441e52cd87da17e48dd52cb8896438a930c2eb05da192c226841ca437113c87151a98aee0ba4175808706f5465e0a2813d024d465609f81f2a2c33e447b383bd1f39449e17382ed1f223d9c1df8dfea1c703ac89b50db906e081e10388ab11170e2c4474207840e20823a8c2e905d615642af837b1135081e103884922c2449c07588a901d20b9c17583690aaa22bc215887f0402222c150909a840f4584095912701d622a4074887f0276125c25082e705d6070c3a8888b040e0da42ab823905b51d4617382eb02ca1b1414e90db10ba07fc45682d10ea21f3c1b485310706438c2af889aa2c30244410446b8d9a05a42355127a2ce208281dc2e905da030406188a68d13021c344446b88d618da453c86f167e229a800c0e50172049a780c2a123f536de13b9172882b1ac420a874899770a9c64a4cb39b7a3bcc1df8f00995b17843194ca78872057c81d4c9387e618d263ec04f068d147e28e851f0d6130a62d883b297bf1aac34e86349783175c2ee84a497271b4c6db4b578d9a2d5a5bace0307923e8a5b0d1270f592cce5998b611f4208ec7834b6187923802599c2391e0d26fe0e989be965707747d840fd81fa025c05b4a8385022a0c0d44afb878a42ea527c1ad03e5262e3609260930718148b04981881a47b24bfc23b046a40321d0c2e51fba1b6c1d0916e92f302541e683b48eef0ddc01747498b6a0eca393c49b092a14122e8c59b0a19133e26e877688073d0c1e48f1e87a7) (q (ReplayFast.packedGroup 6 0x20ac2e3828705ba044409982d106da1acc23182e905da19c43f887b50bce17bc0ff8b3f23760fa443542dd997211e466542d185ce0ba41768bf508f23e02143c3891056171c35980e10266118c00b82eb05da221498488b321ee22e431e86710fee1fc43f29317238e1594430826f1189004e1c4882b01c204cc23186610a4e031400993090a3221d2009c3891056171c29380c50026127414388c51036065481f84a3092e1794088851508f20e2425184970bca005c17382e905da3dcc7c08f97210a392c258822f02e613541b38ed4850f03141c4882b0b8e128c24b85e505961c0c13e8b14818b0ba41768b3f018a0ba4176920a84d33e041ae8f8281c3038423682d081c320ac1c48269086a0a1c3d387e5002e0384204886681c320ac1c48269086a0a1c3d387e508120bb417590f7071209a421a887301c2231416587e708b5038625184970bca0f4441586bd04d20e2421a82870f4a1f6c337863d0f461dec3d387830f561ebc099846300260b7424e82e905da4ba40ca88570aca01dc1b987b906660cc42f385ed0bd217ac43883e7017e058c388840501c20f2c72184b1257d09a61e8882b07120bb41758017110e43dc45e8429050e1e9c3f2862508da128c24b85e505d209a443c8b3f116e0e6c1fa8f9487a320ac1c485c707a20e3c41643d190560e242e38898826704cc375852706fa0fea099c6eb0712005c41582eb05da229443e88a121ee10d4143889f0f4e1e8c3c487e50f1a102443685ed07360f44099906c881317bc20443899096222c41588af05da0bac00b887f21ee22a4455842b050e1e8c31e845f0d66190415d87b50abe22b41c6888e85770aec1608f86859b17bc1c4426585ce0bac1768f551f0a0ef47c5411185d604447c542078bde099430841c185d20bb44408b3f10cd04be3518682822311e47c44017802e0e4c40540c587160fda00bc017022220ac062883d106e172440d85c7259e1acc31f8207038220bc15291fb0ce204bc7dc4207822220ac062883d106e172446288311036068c41781c18402203a00bc2cd21c6005c2a788aa802f0b3408890db10560314359863f0946125c10385e504fe006400b84a10b8e10d42e482d1118a08ac0e08ed51d2a0a0489d438984d64752166c42710560314359863f057a0b441668641115621bc22e8388859b113c16682d11056031435985c70a9e172440d84f30bde45ec6098845040621dc10092da89e7109c2b1845d0d6618fc27945638b92206c46284270d660ba417582ed0ab2158c31c837b029a11bc1f387a70d361f948e3825f0c6d18e698f92e310b5158e2b185c98c7e059478045639036080c854454f818a20ac168863f057a22e443a845f0a33146480188be8a3322cc35992f30f6e1f94204c26b238d0e2641f889b25ca1d4c3dc856510ba2314150863885a30ba41768b3f059b0fd429340c58222081c41582e905da22bc42180c5167e22dc0ff88c30262486c45e41ff87162092062c207103e031410388790222210c0ff882b25da22bc15e845d0d7a0b3445e80e308520a1c3d1878d0f6a10242038389114a46a41684389873a146421482870f4e1f9440682dd05ce0ba42b2855f0ac60db443288c7118a0a7413288550c4a153c2e483bd0dca3d3a166c82b0d7a11741038111108607fc97682bd21c60b3421388a508de1e8c3d787b50eaa159443292591189031610388790222210c0ff882b25da0af406292cb21c6230c213845d0d7a0b34452846f0f461ebc3da87550aca191443242cd840e044442190e310564b2c46186bd08ba109c17582ed175207fc97682bd23522224432846f0a4e1e8c1f887b5070a158446340c5840e21e40888843115e20ac39988c3117a218c1668865018a15942b088a50712231a062c45f03fe4bb415e87b90f16031445b852707d22262166d2ed2352231445282650ea21d2c166475188be07fc15e87b50abe217a399c207117a117c43c8111108607fc41592ed115e0af435e8429050e1e8c3d787b505a21d54322c8c50c7309943ab42d1912a2192143c6bd08dd07fe17582ed0c7219145d488bc8223128c24b82070bca09fc41580190026005c25082e7093a0bb406e81ff115e213c3a888c30d7a057c86087a30f4a1ebc383875505a2228c46281c110ca1ccc1158879032a0a1c08880b123210a1e17382ed050e0a1472a8e5d077a3962399c1ff040e228c4628865103620ac3a888c302be1af4457884f21821e8c3d7875505a218e417582ed0c8a22f42128147027611d413a8733050e40a47d981e111491cce0ff8207105622bc3a888c301ba1cca451c82b040e07fc3a888c302be1af4457884f21821ebc3aa829f04de1d5a168c15f0d7a117497682bd0f6a225443288c5053e0b4244ac5650ac222941c088c690c71aec42fc391118d1d4610381ff0ea1213e21b881f91861d461c5889883ff207c320882b0d6618fc06e82bd02b640ec0ff875110ba212c2318af68ea307dc41041ff903e190441586b30c7e0af4424884f10ba46a4462889b1ec2118c3a588210f6a01f43a881ff1159213e81d815b01ba456c3a08c091097226c41fc3831041207e153882b01f2128c24b82070bca0064173800d05da171c05e8f34840f49841038393103d20961fb8526903f081c405c38b10391bae1c9837f103d190e35190c90c21) (ReplayFast.packedGroup 6 0x20a453d9193068120ae353869f08ca052c2338a9d14fe08161028636847b208c21381430296049c62b812900e21194613823d06b60d3c1b08c4d160a19b457183c3047e329211ec69f08ca119c5068aeb055619ac54e823d194920a6232814b084e050c09480711406049c34f8c230cd60aac6488a97047b08f431b482788ca11a42338ae915d60e6c5714825929610d44ac4823884e050c0a581290d4e1a7c66d482187fe0edc56e4647876616c43238682826709d414c91df04b21a64099481f8da604cc5e9481d88ce2d2c2ef86c70c9619fc358881b8a8e1544345481584f64882409c5e10bb21292407c5a7095e19a428b85d30fae3f6c3948a82874b026c1df83a4901b12cc1e186671017403c3d648018bf218c22c2c6c10b091fc625a8556805b00b45b6452d8a0213f425241bd81ea195c8e7405180a214b40de47e786560fca3dcc7af0eaa4962228c1690d9a03ac5e68451214101b6154909a80c301b403086388f6f01a4637478ba3620c023b2c4dd09b600c400d47578d561a743174505894a1d94282475189ba12dc30f8ff524d614ac25244df89be4942006c00d17811ce60068bc68ca7003432940ef801a03ba399c00d17611c0e00691188dd7003492046c3801a497a27dc00d09f5152e006854a8d1700349344673801a42e2337c00d21f115ce006857280f3003403c4223801a088a330c00d20b91916006908e836b00340da4643801a40e2320c00d205d18f60068fbe8c7300347e0401b801a006a252c00d09490c8e19185088c4b13dc960454f8292449a137c15f0a9d059613781648c2312dc8d945eb8b72333a2f4c64b2341179e25981ce8adb11942b645c98d8a41ca040c00d010116a622f85a88acb0afc66f4563854e19ca2a7c6b7223d149e0ad868a8a33118439c44f382ea311a251c0e523d11286258853a893b192c81e449781d6113c95843638a360d8a235c071085b05a488b440989ee1612202c39104250fbe2af90ce87d305340f9425584ae095434d813287a3166c28343898ae207ca0b2c4f702c90dce0ad8beb08721d043d5910685331a8c34d92d905310d9e1ea831682cb0594176c55f0025082e0f2820a85d7185c31086b085cf2b1c4d7843315810aee1e283bf1dfd09a609f9244845f002c1d94205845e0a620e0c4d5257d0316218843b086e2baa00cc3fb1769004e3618b38801b0064009800d0726224a00cc00d1039004e0068269108e003497f881c801b004c00692fa8027003440d82690a4e004c1f78205018a128c24b84a1093a213496f88ab02c2209c1c388a124121d3c3a98701169e02c405a883d00ce07dc4308c0901b631ba006c2690a4e004c1f784a3092e128424e800d109a0804413400d84d2003442482011041003600986d3018a0064173800d05da09ec93380bd199245fc16588c502c6070410280c5057644143d388150e6a208c8ee881285d305848658b4e85bb12cc17a42d18d824592102c205071e0e344144205840a207215dc0130bf61274143c235019509a60e190a884cb0dec1cb42478da640a2062c0c504da4bac40d41ffa4ea0fcc31941c1a59a004a088c6c7240d031612f8111018a09b440d40c580260b2c36988c5018904ce09e90288223099c40a40e18d4a1a0a062d029027a429c00bc5fb04b5004e09982ed05d6005c87b81ff0222058c41586bd018a0064173800d05d2004c05e88371072038423987a70e6a1f94309861121460fd459f883303364542009c1ff0026070422b90da8383005c0099143042a193417682eb21ee04440b1882b0382474412388730ea610a43d58472848f005c074801322860444415845708d64c3a0e0c1630d7a17bc0608246802f07fc088816310561af40628013002e0ba4176887f106a09949308457110610a423987a70e021f9413480d9016228f41fa83cd232e07041f385ef0d36190a134c0131056097c138931883ff20ac08886bd0026005c0ff887f211649843d388830f12099485f826b193a0702132c0170182030c0e041ff8026193417682eb21ee20ac08886bd018a0ba4132827104d242fc05f852707ea0f9c34d81fe84d320ac1388111115210b422d42658026193417682eb21ee20ac08886bd118a206c366813303fe0aec454903b10ba200403b884a83ff20ac08886bd018a004c17482ed21161e9c3f290bf017e149c1fa83e70bce18442e092b4826709cc4154111818a209c062801324c222e422f92df2612005c44288ab1056128c24b84a1093a0e0c83088a1107a056c05a80df022209c4852807710c21afc43481f710990446062801324c222e400b888520c220f406f88ab016a056c1c188a108be4b7c98488c510362184366816d00ee40a412f90a481c3038421484371075038641e8431117103160ff8393103a0fa4293401381c2207c009837304c9004e415813308c61acc31e84a3092e17941c485c704ca10bc16e80130cde1fc4168811106da1ed42f782691f3a03141c5886a84d320ac25184970bca0e242e38265085e004c1ae8b5084cb004c1c4882b0b8e1acc070813308c6128c24b85e5002e0ba417582ed110a4c2445990f7117210bc33782690fe24c5c1b6826506ba3e3a009c0e10712005c17582ed002610bc9838013071210bc1b9401380260a1c1b3863d06e70e2c00b887a86cf128c24b85e50712))) (q (q (ReplayFast.packedGroup 6 0x324a434ca71151221a455a408f8006023c0ab40cf8c0a033c12d822d13052d266b7819b1a052d0e0e581c71672066c67b4b398396071c6874b1b86220c4c58ac49123552c4671b819b1e892c1658281cb038a39aa582cee90392397a110c0cf0c0a088412e4997830a006a14ec29d0556265a536c2a9055e0a8c5364af780621c0a578c6c90d012bae3018258953b180c12e4a978a5e129254ac04d037d195632a86510a5929fe25a8a3c94f7424c8af4a7989764022539c6bd0d662bc2462c6ab0d3a18c2233c4db24e10b16162834108ce23120a7c6af029e0f92508c6a31421267e21c899e947b147c2ab4a118a5e180a504c4e9094928062a885470c0527062da9064909b1b4c42649bf90be06324d6c603068125661ae8b1092971a9c0c94917878a213a463c84f07924212462c6510949230e8858601094923061e48d66904b0fec93a83f286130c2427443ff904a10a41ff48bf877e0f246af48bd8b6a22ee0539064917333ac67a83bd19d922de45b83c5078e3bd245bcef107923c4245ac3c31b7522ce1e483c71ecd180e30185ff094922c607784228a5314a41a048af8926287a456c6bb0d7a2b0a455c91721ba256a454c61d0c560d02453c9bf09264022452c641110d228e5a591d2914342b405b489f956a2acc4d5489b8d1618ba44cc6830d4613a43204895910e1a8c0884073808a01ca449c2e105c63c9a448c6070a3d223e25f8be69117139444845b790fa155a128c17f042e16dc128851f094922264a788dd016a213a443c5df110b1b1c340488383261c0c31e815691031a8c34c862e87b722041ed899891030aac15489b48233047c08c81568b7b16f405681b490ff0fec890487d8d16190a43dc67910410f6e1578a90811f0f6c189408b811e022c0ab40af828e053405748798c720f9a43bc011076921d6329841c8e8b1aa421146f18e8a1bc2439c41b068d153e2c68fbc868f14a41a344198832153a438c293037d21be329842290db10e421589ac90d703c4076801a90d30a7480947b98f723362433cbe923d904ce110813290cb1b2c229847e90c71984430c08103e5217e015802702ad087e100827c807f02642d384b31ffa1d643b1875f0e523f7c37f87c918b6087c8c686dd22d6174c06080dd2206056c359874102a604e401f833690bb12cc2d382e101320f247fe88550eb21d7c52687290f92087c2e986b316fa32521d2c5a50749216e1ab8f2290af415c1d8485587921b7482282dc909f213c42a8dfd0786376242ac3b70772378a427cdf71c1521362fd9152909718fc1539034909305a485b48478bf20fb431a402d8bca00b42d685af0d6100b692485e48007000c016475180061d4226fc00309bd1416001850485d7000c175451f8006147a20ac00308291d260018748908b000c642484380063fb2025c003009520fe00192c4907b000c959483b8006480a2fec0030bf920e6001924e8b6b000c2da4821800649aa3f3c00324011efe00192728e87000c5d646b18006412a2dbc0030b6d1ab60019148814f000c053424f8006093a353c00320dd1a7e00190368c87000c321446980063fd2233c0030f7d11960018fee86cb000c7f1434180061ac20abc00302ad08f600185b518f50816345863082ab000c33a86790a8e41bc25240fb812e03ec05b415189361254284414b89aa1ec20a1c4950a0d000e102846508d2000c0a183f51041050e0018143040a2d22001c0030d5a081434f862f0c62119423487e68287000c102869f08ca11a43568467182e050c1f983f50c1218bc1948bf902962d64909859f0b4a0eb45ff414b98ae08cc5ff8341243d050e102815502a2050c0a58c008007000c3a1823d040a08fc41040038336000a102c6a7040a0d741b246a7847620e40a182390d4d20e6102835f06c920de195850c8d4f052c091820506ca1a9c34f846508ce2c6a41ac015037d20ce0e48b829063164c8da482182aa05440a1814b104120be26e8508905b042457d482ba34a0d1a414c0b7208a0bc2411c5a7101919fe2e9848b1fa90bde0ec9042840b0bdc33f820508ca11a42ef83f48cff0bdc411867f247205443a181550286052c0cc8c00904719fc17b823f1045209e003929090470bdc0aa81510286052c11e882196f2035c600467f84760bde34f86a7084e081417b867e840b08144118821233d208e2328467018a208c214842f1395208e2338465018a272421a89c685ef208c415882718ae20a41e382f690532e341e2882890570ee41db882986b2319a413cca507860d646264823840a109c353869f10421a0c8cf4821840a1194233882117e22702410c46508ce2da217bcb7905ee2e341dc83c316e62d941948a728683167c2d285a720e22f7211ec62306564252102c4270286052c233812900e2208c11e82050682281c2158a00868310d42148a10840b052c2138823047a459c233820508522092102c14b084e050c0948127104608f41a09167040a0ffe2158952840b1a9c34f814b08ce2b7c15582a5152a081453c434198ae119c613835b069e0d8460e8c2318760edc1ff91bf15be2bfc3338bd7046e30fa11ec14b084e050c094807108ca119c11e882706820d6c1a78c1d1042308a413c46508d2119c5048a0d0736280a1a0c823047a209c21381430296049c353846505560a9441583ff085e) (ReplayFast.packedGroup 6 0x157c47545b784e623da2bbcca502ad0a663a184a4832b065414c85770b6e18cc65685df17ce0d845d845b78aee065414c809d096a3e5c46286e11a6e16dc84c8f670c011b8614c81950aee02747cb88c5096a3ef469b85230b6d15de2bb81bb1aca06547488577037640446b24577981215dc8088a548aef3c2480886e0832b1f540dd81950aee2ec65d8819d1a03358c79c81c51d1d1f562bb8c08832b0d842bb81950faa06ec6b247d5a42a3fbc680819b0fa934066b181cb1e7130267229214832b0a642bb900905e6124472281951fda067474781c71e7115de14c809d0a1a48647e784bb001242242838577236a0e3c106821305b61b3409f8743181207ca2bbc29914f212ec2bb908914ab295468081cb1fdf065c7234d01832e38ca52ac19719fd15de698901d1e110e162bb8d008533410c52a859b195a414c2b486cf013a0a648d5894a853329542cd8bd50bf617e42fb8cad0c663fbc0be8007070a165490a8d651c7607f414c4fef8b362954748cfb90c6529567488a55037616546b24a558b2a2952722c19d032e391252ace910b360e346b2921514da07f437d813304ce09cc52a4fed833a3e7a748d00905e60e341ca8273128135966b28fed1d22071479d4fed839607247384d659a1a35940e38d3e9a03021c0f94c5187020c4261dcb7905312da65b482c5833a065c68042998df616742c784c3046a0a6416241bb83ca31441048133037630ec0dc4251830e094214cc6fb053208223a2c7451de50e161968385063131460f28c509fc70d0426f86069f83180c12b4fbf897642227decf810da64614814919504193ee626190089f6712b42588f129f57072c9134f97896e185430f85df147906de0db820c9a6f143466f8df70fe133e6734819b1c252da669a819b19f10656848820b03ca04cc5c18194960b2c145b48d36814347047e980a1013e022c8944f87828e07ca7c2c02324a53e061098f8104113e0e29c8ac69f0302340f945d584260e1c04245cf864e337a242c5d5090a173a36ac1fb070e1b5418c45598ab2483a7b4cfbb0a7e495a7b3c6d325e90bb61768ad087c33fe47dd83df07c2139429f4f6585860b241044f618daa06347d8818f019a49c27afc56122892bbe3698aee9e6b136c2844cb980fa42ba577c6cf04252a8690482d315422bba4e4c0c5086a272255fcddb1bea0edc6ff4a7d893e32e24c8ca8f09ee2a3237bca7d13221bdc54d4abb957a2afc2158aba9e4f2ad422d8a8894fb29f44c8492392be0a844914f018aaa15341094bb587da2ed2749c3ed24ad16de25a84fd0b6d39ae7218d51021633aa721c10d020e37724d6c6790cea26b271bd2ab08b1326e0a28c9a94cb03bc2124a118d5628424ecccab07e902a6139826713b1029605280a8922f099c532430986121902463c6af0d4218d2427c8c7109e0f1c48b4e2793f613dc4fc4e15897a147c33a8556868f19dc325834706d1329620c80a698031b1c3174b5f9f562d7c65245298d9a3002292c5250a51380622383ae92971efc4a54601858e17ec28f45878b0e18025afcfab16be0f147d24dfd8d8e226a6fbc68b10212f5e5eb89e69bb31b1c34149ad858e26b26afcd61020e37fa681d06525e12976139826714b933de2fd822299db0fd48068981167d337e24c84930a112756136826713a9336e7b48e0107923e82667c6ab0d4a16fc2b941438936050a4cec3b71f2926464c889c505422672665c56121f932e624a855699633c746e58ea71e7a411c79b4ca59eee0f1c7b74c9d9e7a372c1e38f36993704f409141558aa20552613c16124c5228e1ca88a2840f1afc10346518ca2309a39bc1d30e6d29ce35d8a72914f074c453488f83aa223a64ac6cd2615207e35e908a8e6309e440f46a782fe1a9a2d4c7310b51324e23091329923056c8954c858d764552246c51726050e8624683a098f71aec86347e785c648da28ec51d0fcd319e139893698af40340c391b6989b36541e48e92988f3d9c7b683c71bb530fe78e8e7b1eda3dac4078eb48c7b18f412c4a7b8db64132285ca7b0a15245e1dd89171ec930ee24c800f032102a60548156984f08a414b4c238d9e18ba578c22705292a5e2da88748c8b191454b44fb89f62bc234bc0770d2d231e84288c71ebe213a053c0a70e91307635b91ef2181230e461834084df0a9c1374c1792d627f44fb914b13cd2fc65f889ea962b063c58a818c982727dc88489e68d2f18fc34b4c098c9a26e2600c64b06812ffe0cd8c0497f3152c44a4bf582b643d25f8d18b14292f7605c80bb00352f5e4fe82ad12d527be0ce81971c6915ae139826d13dd152e2a585f7022115a62b4856b10261d5a5e6c17f031e1a9e10b86a68e8b066c713441382921d12079c49b01e6104c00d80ed20812f1e0a280530c792116381884497830ec497840f381e603c432c4bb19dc634c40e28e64975b01dc34b4ba98f1243ca5c6c36501792ace0c08c0490db20842f246018bfa49c425243098c020c22173c2e710da2acc4da49c98852272212ec25b045a09725c1c007001e446c0be4b79892212648e6817c96e7066c70a4b6d839239d25b4cd07038e349a5b2c49109361792536c27304da2a3a4c6c52b03750a76536829d131a0a944d34b59838e342242ed04710b92d4604c8b7c83830b840e04a7184ee22044bf85fb04ee)) (q (ReplayFast.packedGroup 6 0x22ae50a8a0d086625c2301c1d904a210121a1d0e50c960d0c4dc4251871609421f4c2250c06096c33083e8907f14c457946078872280a211ccc90f0e06646bf425186c20cac18f832506ba0df425f8ff50586400c29881d9202e421c10687d5000e00240058af304a2108c366812f0a52325444c883f01ee05fc0f5824105aa055c06883d9109e3cf44a84423a0063fd425f837d06ba0c7c195836103b21f542988af311ba09448438007041a405c1a683250586223c91f924714fa064c0f9814708460a6c48a8adb04be0b5c5398a3d0c0e0f5c455884f1112066c4a683ff2185094610690170a6209d4099824104a2245646e8adb14e609cc7f782af122a257a56dc8dd12ba056c56d826f12490946366825111312bce46e815b11ea23cc96888ea91331b3444c48dd91be236c0b186bd08ee09cc64288dc95b72b6c57a92d115e540767bd83f49a9b05140a68d4ca02f03848e9500f9fde04340858ce6a007076c0ec87d51ff30d7409541a7807245d482a81a69cdb34e477581c51cd93fd60ec82129fe71c0c0944fef9b623b940848d269fdb027c1f3425183da09427f2cfad1de93f8e64a89b89f8f2f1c12c4fbd87ca0ed2680c52323b6440267fcd01033633fa6cfc6890419183e30791fe95ef0b2410745ff9f5e3ed457b81288197126c2ff80ca8d5f1a6c3574a9786420dea493d1fd23ee249c14f88e080a7039c02944138936104c54b442f9f761a246cf441f9bfe3e741e08f9081df21d420f818b01dd0ffe1ff842e9bf30f1c6fc457787b20f5c2bb4fb789ee2ae241cc6750cf220e27ccc0bb0c7231da7b3c6731b71258634790c4922b258c4708961190a3d72399c1690e6510be217894c915722ac64289151ebb057c23b442f92be10bc4ab4f3d922643744a64915928e157c48a48458176211279ac3ad25e13c3e08388289d2331dc4134e4589ca0f9a70cc3c507863fa26fcc3c31b8537de6e983c51e4936e60a3813f0245328e6518a889b3f3ec40c684e1004e0dea592c295028a2c9235bca730d6e1b0457a40e18d3a0382052c0a5107d04be34d812e935b26b413e4d6987160fd241dc4111075358e25a8f3498ef047408b8156922b245463b895c9a9b014c31c4d378e863fca2dcc5b91e6d33e63208682995b041c6b443098d4a0c22652c861042129de2da906a933b45844ce83c314ed26764ce8f6c8b733cf41e18f1c852f2fa48f68297052a16e4833440388063732646c4f70b01272e075841e938f272c21789c684cb0d341324c8589ee3212431c651044e218a633c32b1fc91abe35186ab0d5e230a61dc3851f761a2253bc3b91eb9219e4338b9090e30a8c1578a768f0f3e643c38df9077a377a026c04d10e120d62958291106a20fa5f8c00b002a46f40be48b9917222fe45f8d4d1aad21a64278868934326845f84aa3927210e446849a198762a8c15789a098770aac15489ca985f145c28a8e6e981708242c781f298132e4432b91ec97f307148cd4bdf89b630ba592cb25052a051c3b24bd7886e116a5d8c00b191928ee2fc903293ab16cc7e143db87b62f5a4e9c3c30cce2de20cac391032925961eb84148bc33f1c81041958b36302436781951f8617ec11a862e832b166c0ca82c30bc2085c2b4c19b181506562cd8c090d9e065488e42c5a11a3c5c3358f0e832b16540ca82c5046a17842b446d584da099c51d45e1871a38ea2b4c1c30b3615e40eb81cd047e48a43a2922716d233e4258803920421ef43e18fdb0de62ff462a8d9e858b06542cd83951f722da416289d51c9a072c4f742c597be319a0cac595058a30242cd86cf24ea080c86b8194858b166c604856924ce080c0ca81fd17f217841758c3b176226344f7900b058a1b541338965054e274a4efc96b054e277a61dcc09040617842cd839503fa0e345d8898d2452489c8058b4311d12ec610181fd046a30ec98848c1918233ba5bccbb10f5922d645b8db3116a3702162c2c513de071462b431596f20c52633c8e7221223ca604c59b071a0fec6044bc7829a2f1a62bc19d032e386260bc3ff12992f7e913922903962da2542c2a31509265615782a513292ec680b84a0836306c414b82270536006c0a2814700612a661368273153129562da83ac93b709b463347d58042471236ac26713b5175613691768b6f0e4c1094405832a0e4c202456b87161432202c195207e1012273cd8f19d207246e843e1a0b23f8c1964247861600c20cac3e1048e18cc2ef8cad20a62f7c04e81951812410c0be9009046a08fc003894b0da6139c2b589d517a6051409e81230fa915ae7838eef1a623a6c6dc84ad013220b491544e787c2091c6049053013a2f7c656817d000e252c369863320862ec419690bd12fe17521f0cbb1048e06541f0856b04260e3c27343e19762091c0ca83e114aa139e7138f0687c3091c8218c0921560cb427390bd0daa06540dd85b7048e3024821832d09ce42ac85e819505e63994777817d201200846988db900723edc1798fb103ba0f844bf8c571e1614447fe8719034d2ec61ca8195071a23a252ac27313f51b860cd8e2c8c0306fc0048fce848f180437080930122166c66f850d032a3f3c50d84bb245e00242848df709ba091c7c081bf216e1f564f3826d182d1b860ca88e88c030df41c7819509d6166c47a88f302c644143d487cf0b0a) (ReplayFast.packedGroup 6 0x75c8088ed91d5e3b6c38d81c712e51c6e8088ed903ae410c75e871b0a2e25ce72e81bb0336388a38dcc430cda0d7c76a46ef80721c6c377901516de01741538a8092e3217c936496d896e188c14c92a880c3018464d496b830a08aa4b4c69b25dd23260e68ca4910f1b0c44342998cf619dc4108298914344f479a40e5828e03943b2489990561a22448c4b9105d21ee430820c90f3328c0ab485786fe46223cdc79b05e91fd68ba910f15011fc62af8561146d1cae1c283968d93051c0748c848b1312cc57e45458d9212dc33a85450b1221ec14c46fb881e029a35bd26704251abe3d58cc4870f169c04c88a085a72324169896a82db05b48ab42d3870e1abc4b88163072a25cc36084770f5e1d544b4826d05a50e1e0b6838722ae25d21c3c38712da1abc4b8839512e6147636081630a391abe1c988c88b671b0428ed0cd18f5028609080a0891f0e3c1fb43f984ae16cc25243df8d8622120d4c51703510f3e28e87f0862b355c3348d3a85cf0f3c02e425d8bf221e2128c1c308090936257872b0e5a1ca480a848f0fae14ec27685cc843f49bc1c68c18805b188c195802c8383166c41b41a190ae219a028c2c903420e5402841a182ca07548e28009137208b425f8be720d20514326823b03f60d740f2812f1bb2097413e416580a207642ca8a4a80a3271c0ec80510b22147428687f104f63c02028c23b06c216540b281d900a2059423d847d0382271c0ec823920f608340f5827b03da410c1fb8577034107062ca816503b20704028c9c700a107060b2847903b2070425f90168383059423c823903b241ec13d825106b20dfc0e0855111322c6c1ea81a0838308e40ec816508f641ec13d825106b2491c53e84bf094a28f444883d7034332ac49d40c98d5e161c1ef8d4d019210520b2c1d90b2a059483d827b07c1067e126818e82cb08e41ae835920f609ec0958cf71572336c46a4051a0f609ec1fd404b84be0e541c783930706012c13a805120860fec0b24051809608b413a81f7039a0e3c1c9825f13e60fe2025c38307260e3c12f827d02da07ec048822d043e410c046804b00a2410c5ab83fb0df6067a025c04b07f6067e68089ce80a32c541ca819f00a22ae40e081a10df64aac1738a850d6e11bc0af87a30f5211d43e7831503c22ab455885391ebd0c565168a3118f628ca0e0cad515e62dca028cb1520862c4437d8051062a4aac17381c1141a25f44d9898514e61fd2506c2af158e28d456592a7156107067a28f211e8e373c71a8a0d1d563cb47948b4910aa02cc02b85a703810c565c1831496732ce45b6419f872a389c4b58395033d34061fd8d6499ff0fec8ec83f496db35bc7a281c51d2d273e1ca8e27139d1c5e5b68f44833f27dc35b89d11eba1e9c3d487170f9e067c812818113ad2c4656a8e7515e72c444c1c1c914190fe64c1839507f22bcc4e7cf391f3e336c4e7498380323ec44c14cfb955607845174cb18d7a32c2094c167025202e405d807899ef33dc8a78d5e99ef372c69f81091e6d32c63608a168097326c0258c9b0d59070628a81c090df47244f645e98bd2491c4374cab909e11e49784ca387b222ea649c1071aa921de43b831880f301e463b4c85952a07ca4f9c38f24990fbe4b589f913ce0fbc4f9416582ca2bcc66d4c67807649e255cc9b309ee26c255bcca315692856655900c92ef285421b843512ed05965448ab515722adc0b28aa6984f3b8477583bd1db9285650a843b12e1305e26092a296b33bc415d8dba9693318c25484af1eed195e0ce81971c91109632b8424968719046ec4af7935e404c4cc4425a2c60d2c2124a9f8d5e0f9a4efcc6313be3ddc2578f7493bf12a42558f78931f3f9c54f48719a022f9a152c9df10e226d4152898e93bf277c4fe482b862e07cc1c291e4809f02ac02744178d461a6470a404f809e105c4154af58d3e1432579ca852212264254fc65109492a1656284f71585273e7478fa1101e3b2a4b7cf39033638ca455c96f115508f62bd907c82c305844994089847a02241da4995932a2a144e7442b926224cc2158938933f267c54f4adb96b2355256acb4315aa07145a44ad59d2e066c70d4a0d941a350a4f0c971142a0a9c4f04a719c8e066c7cf4a4b85862bda51dcf651479271e2ca89c703b209ec1094a0d833633ea501c51b035522461618275112127265d891c0938f08ec2ca83e092b30b7c1708f4a928b0eec776491588ba11842318ad4801b0034345883c8bb317ec7e342238bb214b20c5c18b044523761368a4a911b051c8a040af83e602bc430488984ee33da407c1c7101d09c61388c268d6f11b435b48758b36319a439c6d1147514a61618528907f013c439403f879200fa40ec69914e11e2e170878a81e71264079402d896e00b23a4c44d1039180e15f8c928b570b84811455d8b5627244e3455b838a399a290c55b0aba1ec21f0c35906ba076410983e1238a223c0048fe287c30d84301823903b24714005835d097e405c106888d070a400c109860305ae09444ac8f650a620f8409785290e92267446e815b128a2224968894c87c307648e280070c0608b425f820d111a0e14801821304ea0b5c12889591eca0d749238a7d236a28f42ab923f065a0f8429083dd10ea20fc4ce8cff182e32c40e28e8c911b180c0ec821304ea09444468fbb0659))))) (q (q (q (ReplayFast.packedGroup 6 0x4712047c88f0462193404786cb2449023e118848f059207a40f2888f0c9a181c0fd808f04fa08841fa408f891e08c416481e903ca223c3268607106e024c0e8807d0a4612fc3ea824106ba0e3c1c1828f045204bc0478a088c0f148c42188a9097e37f22f8c3d510ed123e44781d1091d15b68078fef1a66041c6dd448f84620d748808c95041108c625e852303a22f9c2ef848f046207a40fd89ac8463074424784bd046221c2247c56d03a212f45f385df0cf219d48be85231186123c202456d897a07445f3867922fe07a4104453d8d8e00346fe438585a625dc3038a06862f09ec108430186021af435f8a8a86032b143628a8e82433814090830110563622180c19b1c1e12ec43d41218ada378c18b8e11096236740908d890336383c8088cf50392133c6e941218ada378c29e830114e6383c5e187591fbe05fc0908de90d6e2612090c56d1bc60c5c70884b11ffe1d7480a87591fba3f6c28b82df09961e548b78791024217c467a838503922efc82d857d0d2e2a02180c56d1bc60c5c70884b105be0cac18f8fff1c1e37a43ac875d09963f6c7ee901506060c040cd8d89024233d44158d9d091a1e445df857d0be22eb40e4863b150120ae0e681ba862f20ac18b46198c3220c2415ce05097e076443d882b1c1d21ee29e832b105e21d46c481971b8120ae2b68de3178606740cd87631fd2362437a81bb17f236723d0c975105d1ade1b58377231a37ca2b6c56d0bc30c9c926456d8ada0d64708456da086383c1ad8cf50ada06746e0456d8386097c0e68b1b1fd236745fe871d0de60d246f98357074e382a29ec56d0b2a38442bc819d033612a46e08d890d6e075c0e68cf51b3a14f42f08b6e8d6f16547088579208606ec6f18d9d091a048467a456d8b36383a29ecb1b0502374a1fbc8430d3e10121c2c517260233d218bc1db19e90ae61a5868882430d3c6f9901103b638445a48de31ba60ae42bc85152022383c0eb81210a7a07740e388a71b390ae66e981d701220d3c6f990111c1e076c7088de3041a0774090d3050eb2066c7ed8d89037636740e387a080530c5c1c280291055046e31c8a9e822b333c1bd410582ee468a042c08504ad00760eb89c90472075c20290110472075c00e8105262a0832082c1d7003a0822024c1950419007608a81d704720074024811b057202e400d885f020a1adc090425384a63f94788425384a63bfc1de8ef084a73eb41dc8eec82430ae408a811b003a012433981570c7235a41fb404982360ae408a867302ae0484119823f008e01245e582532016076c24984950d0e196465189ca84a7011c0eb811b057204543398157046608e411f887b03e6402c248853f201a094c2b6821324ce2e0e81f83f48adb308c2b683f490f7011c33980b90472075c00e81ed10f52dce8448c191f81245e139891690f72db431b93150d3a21ea5b6cc0b04250b161628eeb1dca199c7744b1b847608b41e74b17889e04aa588c0991073042c57d4601897a151441c412d814e04b43004a95943e2a540914a7fa49a065230cc6270c3229fa1e0cf631ef20f046f04b098966174a579cc931bc1032e11280ca95ab166c539c4bb105d292e0ee8190833f1a8c34d86a7033d28363698279226d25f60ec872f8bbe0f7e1ef88948c1f126c24c886508fe111c32c4105832a07e482140a1978e284412d4037806e385c0508239032e398a050cd930142398c11d822d1d16395c74181050e5e31843ee83950b4e39bc3078e8712fa39e425983c916122152307c0370336385a082c0371c2e1d84741810503363a1a082c39512fa3ff473c40a1806e065c70b40379cde028452580371cc6183c525817902f6028401b839509ba141c0828d93046617640fb9062820b292c050803701ae398a01bc1c31a1627cc73c8bbd1772097c0ec8e89096228340fb8e871f622f0c74092bd0eb21d8c2658035006e3f7437a830300be030c08281072149292e0508d0b13e639e452582391b26041c11d8e8b10aa08b472b4a4b872a398c202819d1d0e12ec195882e8c1f067474340a193e639e45dd801f03b63a243078e5703ae2d1474585a7101a3a1452580a10481292e00f81d7168a3a2c3078e5703b63a244f98e790472364c1e48a4a8c1f27cc73c81d703b63a2400f8fcf168a08cc743822d1d16364c73186690c1d292e4f98e79096208ec74586690b4e42cc2e94a3d8ec20bd2506c395141a0e540fb8a3789ba12ec5aa9088941b12ec71e9098939f1434849819493670d5c0954985863e00ba4bec62d174125ce18f87768e3709dc5e944cf9ffe1bbc3ae43cf879e3a7c267871b1d7a0c9c4b949758656101238dc3cf1d3e067476c871b1db625d469284b11ffe1d74757824103961bbc4be8a1a899f0f3c74f897309760f3c74f8197099e388a4bec1cd1cb925d60eb801f079e3a7c7e78973833a3b6238dc1d9079e1f5412043cf8e363abc0ed8d25079e070c0e291c51cba01460048050879f3abc11c8daf0e3625cc76c81db1a4a041c5f68975072a07641e78f7f05a525d60b2871a92e73abc38d81db1a4a25cc75e84ad12ea471400480511cba071401c8ebd257a3492028c051228d25d60ec871a92e70bdc38dc71b1d7a2c5c767482d839a410a38dc2391b5e3abc38d8d25020e3b6c0e584b11b5e0b9c000803b105a3b0c1a58ed48e37) (q (ReplayFast.packedGroup 6 0xbf62bc823b047204840a581050cd207841cf880d05de073c25784bb1ffe1d7c3e485cd0c12050c28384d909b620dc09090a31bfe1034450414b84720bf40a58ceb047604840458105045a33940cf882d19c50bf60e7834904720f446ef822d1b460bf40f081cf029608ec0908105011612bc29884c51baa0b8426584e71b22073482f834b255604ac3438ddd10ae22aa273c1770a2e406c5fe44c586ee0c7c017819b1af50f4643a82fd85fa08e411d8531020a0484334814b07a20d2c0e743d182561a1c6238e4313890d8e0e6905e85fb0d240e741e1847608e4090822d0b4e073c0f083491b450786245808b047608e409084af020a19a43ff41cf84720414045823b024208b40e78da5033e364c6f588751bde20ac0cd8d7c839f08e40a581e1011608ec0908105045a0bf46758ce5039e139a17ec239011608ec0908105095e19a428a85410f861bcc5db41e789760f420f0c14b047608e409081050cd2022c25781e1033e079c28a882d19c615043e186f3074e0d5c6cb41e7847608e4090808b020a07840cf882d1b2507864168239045a369428a8d8b020a08e4116814b19ca022c11d8121095e19a42a087c30de60d5c4b38da882970d7c0a541cf85be169c0bb8669095e145460686e50f821f2427885cc833f19a4257851715021ef47ed8729033d05fe140836282970d3c11d82390242052c24585151bda09844068dd6829708ec11c8121020a19a404584af045a15043e187610296169c6d4817f04c2368a0bfc23b0472048425781ce8297022c11d8239024212bc08286690a821f043e4814b203e14c434381d310a621442e986e50b9a09845af84ed13fa0e3450c414b84760d3c11c8121020a08b40a5826102fd067e2d38a8282ff19a4257817f033e0d8c1408da3078636a20cfcdd7078637b20bfcd97078636420a5c34f047608e409081050cd2022c25782610296169c40785d31b26364442c87d8829708ec11c8121020a19a404584af045a368c6c58a81023f28f43e14105820a075c082823b047204841168da10b4e410c6e1880d05f9041611c81e11b8633a40bf8d8f0072145c11d8121045a36842d38177011612bc0f38dcf023e3f6c5df81dd020a35e40a58dc5063a49320a5c2e102950416262823916b608b46d084dd0a8604148318a371f62067c8788b551b92142c2cc858d0d62004419485b50ca63ef208fc5170f7a1fbc08f41e78b4e066c6bc81e70dda466a0f3cfdb177e07747d88dc505c2132c3c841e1847233a40bf8d8f047604840458039095e4af20bfc239105635e40cd817e823f0d5c6e6408b8472022c08f817f9b9e21d46e5411f8472022c0bf882b033635e2045c17f038608e40e590431056022c6bd8ceb14f2066c6ef408b82fe20ac0e181cb047608e4090822d0116169c08f408b82fe20ac0e18239039608b4045811f99ca35d453c819b1b55022e0bf882b038608ec11c81210cd2072c257822d101a07841a9808b03363382045c82b1eca410c09088a7003e402402381e7092612540cd8a1f1b064aac6bf8d8120ce0eb408f863901163fc21a9c5d320fe2f420f0c23b04720484406817f1056070c8218669095e08b412f851d14f240246c28e070926125450f92ab03c213546f2880b0f0e4a2c59941e18386287c13f8121095e0e7c3c3835303c214546f7451d8472072c273ccf110ea33ba1cfc4af1015078616f839f14d105fe11c81a3038608ec09084af045a410c53c900902fe124424a81e102ea071c28b8dc31b420b7c2d3880d1b9a139c5e887590ebe1ec43e484af09e245aa273cdc305be145c0ba8121095e44841de8dc906a6371c02093050eb23f7c3d891710672132c1fe836b0be2371217ec35f1b99078e25783c30cce174a0f0c23b047204841168d8b0b4e070c8218d91034620341af8d96834714c427381c70396338a0bfcdcf038e36620b6ccd90f4e01de3f286bd21ba17bc8f84019871e05b41c981fb00ee05fc00c8a3319962b1200cc395115a05fc03b81fb070632343e687d30f961cd43f2877d08ea068c27b8aab145e09cc93287fd06ea2af452882fd0031068e03b86bb02ff08040fd86b707060e545568ac31462068c5644077840207ec35b85d1070602441ca8077155a2b0c5188ac919b21e8c23a871080ef0e0c2e8809103f61b14360851d14662abc3f8807702fe078c357872482ff058c519817f0d7e078439287ab2209147627b851d0d2e28b2362c5d1070602440fd8aab158a28bc63d87cb08ea33ec3628c048e2330140f086c582fe1afe0e38982834733643d18475180a07840c081a314a604cc53a46bb991a48f43e946b7872a27dc4fc89d11c4e1a5e0b1898a88131aec20446418c12121228fc4a50c82147c342463b81220072172c0990b4e32da08fc11f19460462082c2e50209181e0438898868715541a1446b8d3211aa118c6cb046108a621a82288b5308ec2024027804e4b0a076c0ed15e105860b181608b0f0b8c4ac408f872a023a2abc3c90b51148e8028aa0891f25944e043478cea0d1a0a7c14f0b0d0d0e226834288d71a9441a4449872a023c164cfe7212e155a160c44f08d50a3e3d184750f5e0b0438881e3017e4452118c64b089108a60b1910683a30fec202408f83a2023c028c0512389023e0e8808f080908861d98efc811f074404789b90012) (ReplayFast.packedGroup 6 0x236446f88db0262235a03ec5e100f9032601d82188113070c69d8fc51a2e067c684407d8b360224314861b0c5a09dc13d80f30976032408a817d21323d941048007001601f41c7809319be48bc0ab81f301a204b495b4115811218b406482390c52022c11d8115013a4bc410d838f0126023491786fb15e90456064822d01e6073414a82390f6e022413d811500a208ec12f838f05261a1c37b8ab681930224316827704f6045407984eb047608e412f81610426288c18b8149019213f41be814b12e207b47b481710d3e4c342f5842725e20ada0a5c089062e09ec0a48051042608b40e1862d0c1212ec045823b0472053c330859f02da448410d834b0592052c5ba88c1056712c4267416d83860b2461f82df05e229343ac83cf16a2359a0a7c089062e045413d8149019213f4109822d02f2288c314861b0c5a12ec11c869f119202bc3298015235e2952064ca730e55031e108814903e502260b684bb0a0e136428690892432050c60c811501e613ac028808b047608e412f80c70586048c41b838f06fa0acc0bc82d505ae07340fa874301920b0c172808925e2053c46a42e5829e2354978840f0435053e67b84270bd64bc44a8814f129d0b2672d8e7b1a1a39c404c8c4d1e1d0ace0be8009001606fc10681f3029a0f946818d6511d9048e0b4812284fb4aec3f590b4818f12ec8448c19045a09f454e80c70a1a12ec8449219071e084c0bc88c882db1434079822d052a0e3c0b68275029105b6028850d045a4aac07982950566045411c816d04f90ace1b4837d231105b642490691c6d045608a827b0ad504562b580f3045a0e4c1c58115052a05260e68212822b29cc91784bb0a1218b41c986290426288c18b8af5039a07cc09f860e81e7166c0a48147028a04ec25d84eb00a208b411d823904be05b413d862d0c3618a407983e50a4a127c66f88bb06d204541c7838b25e2109c0b082b682db05240a38145027612ec2758051045a08ec11c825f0286141c84488370a1a42048af838f07160df445d827d25e205b416b874282db20fc1b4842712a2053c52d816d15c1053e4a68163241e1a4c3cb40f38292051425d8051045a08ec11c825f04f61a2c3168629029e0acc34f82c9094a14b426e8147028a053c0a4813b11764bc40798393070620fc1b48293884e3c9a079c147028a00c40a7813b094a0a4c432847f01e605e41094293828e0514018813b029222ec1cb81150696106c3438659052621ac0bc8b6c8593052427581510b6a193c1c7838b06fa4bc463e816106d2109c15bc92d08b62b8422d82ec856705240a3813b09761a9426b922f094a0df42df804f10760da2125c41f078e0eec7ca422f82ba291210dcc4711660f147ce41d58216041c6b641cf8cd212bc33f41ab896602642d38b0e82973ad47b68f5305ca39ea07bce7f038e3de2028c16500a208e40348ff880a301441ca816480a305941c7823903b60bdc0ec822d00a212fc1648165114647140058009000e08ec00c839306ba0d340ec8093011a3d947c0888b03b2299c12f8af719ee03dc4278ab681ef052c07b8157049647e20a5c5e907f618ac20c408b847608e40d5814b00a2076c25f827b04ee022c11681cf210e0764003800b004a082461d827b04123d9413b825f02ca16540468449114607cc0c99247071e0d741c98f7f0d8e1d241f7864710d101460ea8050839f0d340a5c1ab04ee073c045823b047204841168dad1ba238342d384ab0296410c0e1821b04c220b46798d9b05020adc2798e0906a237c210dc4cb099a379c7dd8d86829708ec11c8121011608b46d685a7035609ec0e78e0d1ba209dc3048de1056229340a58e09077a18743158dfb1bc238342558dd11b5a086c0e181cd1b360a041a58df1235a413a10dce0d095637446d682090696086c248849b107a05f4207822e843737846f88fff0eb23f6c10d42b189560bf210dcc811056063c6cd81dd0502010450141ab843608ec11c808b039e0ac40908e0d095637441168dad201609841a784911bc237c40cd8d871056366c14080410a363ffc3ac8fdb056606ac121830183ba063a158c2390116086c6798dd1045a36b411d81210562410c41681c31b360a0415b83571c110ade335810d12ce1bc415b42b18116086c11c8cf3039e383415881cd03763202158c2390436073c0458de10476048470684ab045a36b46e882b104860acc58142b1824212ac6f08fff04fa37446d68d9b05021d640e28fdb209e37c43b1874705960ac4086834b1c110ace394819b1e9a361c4158d9a84370acc0ed82391ff208e411681cf097e07648438025011608ec0b28121072a112400c827d14ce090c6d08dc31b9e0e4c2d38bc3095a2ae418091e3150a21fc3ac83530e5210e42b1821a865312b42d382fd8cd60f0c1a941e1a00e074c45741cf839e07842c9850d05670e3c4e341e1839e164c25d827b04ee076402881e12132271c4518f8083c3164c90b8a731f01073e43a808b0472380a0a5cb7514990416194924c811708ec11c8121095e022c08286690296073c96a8482839f052c0f0823b047204840828669095e073c30485cd190e1f720e7c2fd029608ec11c8121020a19a40f081cf011612bc6218fff0a2e1d8c3af87470f92173415984f71b310ace2bc86690a6208ec11c91990096073482f82b30425))) (q (q (ReplayFast.packedGroup 6 0x1f44ef822d06be0d2c6ab8d551a76354c68b8d4b062a05dc2d382e30a2a093462d8c6104860a8c37284cd099633f410e8d4880d308ec116808b00a201f4926803f006a012c4ef823900d23c8c7b88f751d760d7c1a58177013235547ac82e3007600143b687df1ed611e40c1865f0cca078c10c421d885e00ba0f1c25f0782460c17181771e9e132c181879506da1b8c0cd85190e5a08720c1cf6b0b4e2bf42e68f630c120fc41e683d522de3d3a034c23b045a022c028807d249a00fc01a804b13be08e40348f1f1ede3adc33481770b4e05b41a78f5505c614540bf824d1cfa31840e9827f143e124c803416d9e3e354409581cb0a1e0b4c0e68e7c80d308ec116808b00a201f4926803f006a012c4ef835f069601a478d8ea11e4234ec171803b0a2a05dc04c85a7000a1de438a8b85099a132c1b58e31011300bc78c406986be014403e924d006a01a40e181cb1aa62b6c0dd819b19f901a61a5835f047608b40458051249a00fc01a804b00d2345c758803b0a2a312402e4069847608b40458051249a00fc01a804b069619a40cf809902ee0d7c03481cd01123f6473c8fd505c600ec07fc0050f8901a61698f9313f9012e1e78f251ee63de40bb809906be0d2c6ab8f5b03960b8c01d8182806b00fc03e8051011608b411d8035079e05dc04c811301fe0d7c0258f431f4a01a403888e9038e3a5441581038336392a07fc23b0116014403e803f006a08b41e781770132493407f81130472040c0958f431ada052e0e5850f05a6073474a41038476022c028807d007e00d411683cf02ee026492680ff0226277c11c834b020635c45e18759217623047ee88bf08f20fcc1e683d522de3562081c08b045a08ec1e7809902ee014403e89df02063cc47c6850f1d1620ac0cd8e4082070b7c081411385be3ea47d38bc306be0d2c3b18d731f1e00ec00240ff81fe3d247d3810706be35ca07fc0f9079e02640bb82df13be012c067834b01fe351c79881039ffe00ec96440ff820e35746b88bc30eb21d747ed901513ba034e688882b03363412067c1d51e85012e00f835f0d0e3d0c0eb8091054a01cc39b8294806b0b7c01f8051047601f492689df01160f247fe87590ec61d7c39486ff0f9200d402a835f069e012c0bb85a70dba316c63081ab22d62c246168f3f1e563d042f7860d02b6145412280d30f61012e028808b1ffa1d7c3e483c900fa08b47688ed31d523b043348515090a13dc5bc403581163ff43af87c90ec61bfc1e4803f00a2493411680cf006a1b740258d151a4634743348641171d012e04583c91ffa1d8c37f80b700021bd402c403581163ff43af87c90ec61bfc3ac8729079200fc028823b00fa49344ef822d047200d402d85a718c206ac8b58b0904de30dc304804b0fd224f202dcead020e348a01ac22d0116014403e924d007e033c1a58ffd0ebe1f241e4823b13be097c01a805b1a2a346469086690a2a12145bc86091f6d016e0458ffd0ec61bd403e822d020e3aac752803b00b6066c0e480579c3e20ac72940359ffa1d7c3e487630dfe1d6439483c905be05dc2d38c5b18c206ac8b58b09057e17bc0ad80c10cc600d429a87b101fe015c0e484d3204e440a07fc0dd02262c646a180d38e0a13242dd40358cc6056c06e803502262c646a18d3d0e0a08f4537403582b61bd406e805b23362edc01a910318421c3a067cffd0eba40543af87c90ec61bd437f87590e520f241b480cf18c206ac13f8d411e820d8c73981c92335033e7698ea91a3e025e0e581ce807f014411d807d249a277c045822d0472109c343803f019e04ac1b4832f01a60f1417a8afb0ebe026404d80970f921e741e780ff0cce078c92a8485088a168c205878f19b103fe756866b1369034e213868713be034c1e380ff1e463aec335838681ff199c4da40d3879e3c946ab8f790396143c16981cd1cfd033e01f8051047601f492689df011608b41a780d3019e0f3c04c8afb1eee3de47ad866d02fe03fc73f40f780a208ec7bc866d0df240547f580f701ff20ac0cd8e3e819f493401f834f01a6007c028823b084e1a1c03e89df0116097c1e3866b070e03fc17a92550b121d643b1875f07fa3f747ef86ff0f921e7407e80b70ba612142228001012a122c2d185a108da1af466c84010f4e1e8c39a87e50ef61e348978613081645bc19c89b51576295c1ba8063019e265c51a40ff8116014403e924d0476277c01f834f01a60f1c3358387045a014475d8eb90cd608ec213868703ae27f40e38e551056066c71040d380a208ec03e89df011608b411c825f01a6052c79188551d59034e1e78f250132386485d403f80a208ec926808b045a08e412f80f901fe042c0848103025a0d3c01f83cf1e4a3d240bb809905be38643d6875903ae024494e80330db500fe028823b00fa277c045822d04be052c7918f451e5e30d47568c3905be3ffc01f81770132169c909875901a601d430587290e1a316c39a819b0491052e03e808b045a199c0a58ea11d4a3aac28a814f93a613dc8ff414b8cce014411d807d13be022c0bb85a70fe61f5c3ee87d90ec240547fe8f211e360b8c28a87b109de14ea096c109021634ec6a38d451046345208ac82d1d2903ce079810b0212350a079ccad1e7d01f62cd807d09b612ec7e5406b80d6402203ec4bb201601f2068c8d5119e) (ReplayFast.packedGroup 6 0x1acc034812d0ec61dfc62d805b0aae3f7c8b8834f1e5d01a63fd8b7d1975016e42a83c9074a2bfc219913f02a61fdc42e8ba8807f00d403e8051047600c4631808b1ffe1d7c3e487630dfe1d643948005045a022476b803f0216016c1af8ed2807f3ffc3af87c90ec61bfc3ac872901123f741e488291ff602547668ec7007e3b4c03480a72426182405b8e0107e902de1e683d522de3afa053c59f0b862e2483283ed138501a61a9859f17120ecc22689c4807f0f2441480950cd60ac405392548063001403e8051011608b411d8031078e00fc03489df1e463aec335810b070d01a6028823b0062109c343800501160f1c11c80b70cd601a205bc03f00a200d41928f3a807f014411d8031084e1a1c002808b078e00d411c8667007e02dc130812b138a04241928d3e816f001433380510476109c343808b078e08e4034c10b138a0984095403f800a00c433384af01160f1c01a8051045a08ec11c803f025a0e1c0678ea0807f022c018822d00fa00d4002803f0216199c25783c7070e2bb475980690f861f0437e879f0f9202dc22187f3012a029e1fe859f076501a6116834f011601f40028031078e12bc01a803f0216199c1c38eb10a2a0e341c7842704723f540e181c71caa084c39b900702d209a48cb84930d5a2a5201fc667095e0f1c7908ea102ee169c1c387f301f21f5c78e838f069e0c7c39b8f190b0e30bc5cb4031806200fc130835f1e3d00fe0188261000a00fc255803100a2022c11680a71d6e3dc4334834f1eaa01a40bf827f03c239f2053c35f006101a628a82e302ee169c1268c60807f00c403e826106be3dba018c07d011600c401f80f300d20d5c7904069811601f4079800500a208b40838d531a4203246b7403f806200d411c80d3014e001403486690116041c255822d047239ac68b81770132169c1a58d4b05c6145401f824d099a132c62d8cfd1a92090c7dd40d3806201a40698f1f1a7600141168ea10b4e022c0bb84ab006a0d2c78d82e30a2a00ec0dc871509963c7418f8f1881a700d411c80a7864a0d5c67b406980a2022c034885b01160144034823906ae2bca018c005006a014411d82390062029c1c7832506ae1a1c0958f9b0cd22382064c4af0cd20d446ad817f105a343a053c035064a0d5c79b4031800a00d403e8051011608b411d89df00623a847918f211e3e34ec0bb80990b4e3c741a5831f1e36224c78c85150076132c7fb40318116014411d807d13be001401a822d0062345c6a98d51069635543348d4f0b4e05dc6a5831f05c614546a4824d0996318462d87b30e261e2c1428283202a1dac1b7836d0a7645bc2be80d50c0500c60458051045a00c47b88ebb02ee02641a58f5905c600ec025c6db0dda0162018c08b00fa0014018804b1eae0d2c7b7404b8116001401881cb00a208ec03e89df0cd21fd40d28b1d006a08b411c838f071a012c1a58eb11ea205dc2d38f53063e3d2c2c384cb0dca144473c81cd029242c410682d305aa0b5c0f4844f014d012e0b68eb68063072c28a803b1faa443c62a4005806a0144045822d047608e40648031000a3c947bc8d57020e012c067c4270cda1a1c095838f11c100160188051047601f406489df011608b41e78099000a04b457d40058062022c116823b079e014411c80051ada04ac7d380cf02963d0a002c23b0116014403e822d079e05dc04c80c913be00c47ff875905be00146a3834b1e6200ec36d40058476022c028807d045a0f3c0bb80990192277c0188fff0ec600143ac8fdb069603dc6b98d5d0306034a07bcfff0ec61bd408381130396017a002c2df1e8e35c441c8fa5000a00ec1a58f8c8063014411d807d0192277c045822d079e02641af803101ee3d1c41c8fa481ef014411d807d0192277c045803101fe0d7c11683cf0132040c41c819b1c7100c607f834f06be00d41c6838f003e014411d807d0192277c045822d079e026411c8f251eee3de47b98f5b021619b407b80b702fe086c73f831f03a61cdc134919700621c0c95c821281ff0d3c1af8051047601f406489df045a0f3c07f8f251ef23dcc7ad866d02fe20ac73f40ff869e0d7c01a838d071e014411d807d0192277c11683cf1ffe1d647ed80ff1f4e3d0c7c5818310563a5207fc08b045a08ec1e7809915f603e40eb900b042632fc24892c68193014411d80c9006a0c947d140c9811608ec06480ff04c20d5c0ea40ff84c208ec064808b1a8e04241ab8f428193022c116823b079e02640bb8035047203fc1308d47064a0c6c1a48357193a3cc444980c881ff098407f822d04760f3c1ab8d6d0a1e045207fc26100a208ec21386870cda00d4045822d079e02640bb807d047204ac420866d064a0d247d08d671f1212a40e5803b01fe3faa0d4d24d1e41060e0e38281008206a2044c3c9035501a6034810b020e35aa034cd4502123d0201fc17714d20a8c372403580fa0144045822d047649344ef803f006a01a40c181071e3e3a847918f251e420d2c0bb80990b4e3c6c171803b0a2a44b471881b90ef21c545c284cb06d602220dcc09902ee00120c1c08b249a00fc01a806901f2014411d807d13be08b40c186871e3e3dbc7b98eb71ee2354433481770b4e0d3c7aa82e30a2a05fc1268e7d18c2074c023873704fe0a8c14f89f103f606e20c1c08b249a00d403480510476)) (q (ReplayFast.packedGroup 6 0xc5c1ae8c82862f179c3ac8fdd062e0b1c6344317862e0f0c2f387590efe0e8c63c865b18fe0bae8b683d50936314453e410b86b20d341b082c308be117408582eb188a0f2419742eb85860d840ec834d06b20bac255810b063a0d8c17584ab02160c741a0433d88be117493f410b88be117458f83c906ba3ff4598875f0f3a10fc0858b1885d70d941a98b1f16462cdc25a859106ba3ff459887590ebe3f7c3ce833d05d62c2c32d8be686a70d9422f845d06a63114197c35d1ffa320c197875e86cb0f241b1c3c706ba314a1a9c34109660c521a0c45f08ba0d74940929918a50cbe0849296863b0f2418a431788be11742f383c324390c56940876f05e90bfe16e82fda05645e2176c3eb0da22002175c45f08ba10f2172c3c307922dea161c2d5058633741b08359069a2d046328c8f25021dc47ef87670eb20b1c5e18c7519ae136c2c8922c85ab0df41c5846308ba0e3c4a342c385860b5418f8cbc85ab0b0c16a8c8f06ee14c4231845f08ba2aa4555823106962ac4666866d18790b5616a8c6509620b5e949928285ab0b0c164c31b24990b0e63a846308c20bfc3b4877305920b0c5a042c988c6118417f8fdd0eb21da43b98b85191e4c141a48c6485874a0c16142c788c6118417f42c3869e323a15fc81b02210ade00c82b7071e38ea15bc01905860adc0fb8fb101220e5412f86eb02f60e3c1c982bf105e29b4319823f046a326c5e94037807200ec01b42c3856e023412f840507060e3c1c98985057f059c1f98a15167e0ea407581128533113c14c42b781220e3c536825f002e3f0c1198c9a856b09b454842b1a07e0842152c49b20ed0a8e1ad832c853f0a4c4804299942a0fca149c38f052609b4149839322122ad2149c019071e2a22146c53921890a2e0fb840485130e2c9264285a22213a4142424b81ba0a2202bc24b083e04841dc8df4807f015c01f428580ae147a03fc05700fd0a0e02b8b8c8503015c30c427f80ae180213ec057053109a602b896c84c3015c2a2412980ae04a2016c057005901e602b8078849b015c2bb424980ae34da122c0571f31090e02b8a76847b015c422422d80ae3a4210ec05718ed029602b80a48437015c247411980ae046210bc05708d5082602b8f96840f015c20b41fb80ae14920f1c0571295078602b88c283bf015c43641d580ae26fa0e9c05710f906e602b885e8357015c441415580ae0552001c0570005069602b87508347015c26f418b80ae14120c1c05705d505fe02b841482ef015c421416f80ae17f20b6c0571041059602b874282af015c321415380ae11a20a7c05708c9052e02b83648273015c1a0412d80ae055a08ac0571179044e02b887882070cfc34440ff881e0da207ecabf01ae317207dc55d17f603142e58ade81ef08542e080b1011103ce21c815f100e40c412240d58db205bc06a823b20510356229868701a71b640b7902907260592067c4e50315032602b83f6816f056c87740a7a25e081c10a85c10111027619f837a81130014120407580fa370c04e80750111027603e924d1b8501f60358dd1096201f46748fff0ec61bd4053809d1af220ac8cd8d8e814f01ac6e880a71056068c03ed01100f9029e6bc809d800a065c6d8408b8972136c18e850881130c9c6e7406b80d601f66e78075800a06746d8406b83b2164c25a80051b621e840cb8d7880b7082400c820c80af016c926805680d332645a7405b80ae0c941938217000a231c8c7856880af015c0ec8f6480af3d9402b805b00d230cc66881d7039a08d459a8bc917ca143c083823f16fd016e58e805700b6070c03484f919aa30cc3348c4280d3066c10b405b842e066c6684057963a1aa435082c70586015c0028f65038607640e6809d03820cac311868100b620245d78bab179e19a42ea405b858e0b0c71d8c0e80af40440028217032e2c4a028c6770cf61a9a01fc7430c6900f61958c4e806b0b7c53d4031a60a1c640c14005811600c4002803f006a19a41e4807d00a208ec6318fff0ebe1f24584848b16f247fc116803d0eba40540e781cb00ae13dc690835f1da1015e33491ff07923ffc3af87c91612168c3ae9015039e071c3b186ff01fa1e743a3810b088a1ee466c828d056900d6045807d000a00c4028823b18c600fc01e83c9045a3aac01a848b0b46169402b8667029d015e7558fff0ec61bfc3ac8fdf1fb63aa41af834b1a2a3a9407d803b170a49e4203819b0f26387c391882b180a2efc7294035845a022c03e8035000a00c4028823b18c600fc01e8eab1ffe1d641e4880d1d523a9c16f834b063e3a947518515099616ac3c8817300ad00f67ff875f0f921d8c37f87591fbe1ca43ad85a70112203401e8c2d25060d2c610403d8792169c584865d22d61acc394808910aa056c3948c6101ba316c2d3809902ee0f2416f805b0516145c3d8803d04fa13242b2403d807a1b6a02dc5ef057e030404c817705be1cfc3a0873d0e6a1f9409c87c715ca42d403a84c90af6144c0ef8566807f01f4028823b0062318c0458fff0ebe1f243ac8729000a0f2417782df045a00fc756809910aa169c630916b02b603e4584827f0d6601a4096805b1cee074c39b8a1f092601aa02dc23b045a022c028803105de001401f8ead10aa0b7c03e8c631ffe1d6461a80990e5231840ad83c90ebe1f242d38b0922d6) (ReplayFast.packedGroup 6 0x424085421b88c6117c10d837f088e2aa210dc07f08ba062c04b8b63007a26bc0e9c107183501fe946809708c6117c03f816b024a03ac1bf8aa880ff025c5cd846308be11745608aab01d601fc49e418b812e0d5c095803d06ae062c0858109020e30b2085c46308ba042c1c5837d1379062e1a48b6b25021dc43b382c705922d9a085c46308ba26a41bf89ae807b00f45808097847e008a01ec023007a2cc45968097166e0cac01686230cb609fc59e810b163e0a241fd410b88be11741e284b12461025e01e8b31012e2c840858b1f078a0152085c46306b20d243ca8b3d16461da43b99282812f2cb401e8b3100460c7c04b83bb078a2c9c58f85b107aa40b487f4097965a0c7c04b403d807a0d5c58f403d807a008c1df8b27165a16c423c810b166e0cac25b802d0c4619dc33d83f102ca0f5c0c5410b895a0d741a58b3d05ae2c8a02ac2fd17a100f61ab8b1f06962c8c1ae804f1679008e02a803d004649341928b2c80ab0d6c01ec023058600f410d805502162c7c62983c7003a2d8a085c055043600f401182c307860b9400e8b3080ab00f411881d302160d3c02a8cc7009e320a02ac2c309660bd43af879d0216117c22e8055087a19ac61c4231807a008c08582c3163e317c629927b069e311210dc03d0046086c01182c304620b541e1809116610b5616181d3009e01541a78c8280ab12cc02a42318046042c0488b3c8437024458f4003863e000a0e9c2c30966008c0858b3d166201563cd9286809f4a0c3b787ac807b008c08582c306be0d2c59e8b1f164612bc28a92830ee23f7c3b387590f7a0bd4011810b167a0b0c1de8b27165a11e458c86691faa0cbc0e383d516162c84415831d160d008e1618023095e013c02a928505ea0c543af879d250e00f463c834b192d025e231845d156a0dfc553403d8586008c01e804f00aa12bc17a875f0f3a4a1c3ac8fdd012e0b54001834b0435025e25782f5062a1d7480a875f0f92025c610405580aa074c622804f0046042c161846305d6314c33392870f3a1f043908bb30622215c118833f15a50c46952833f25410bae18881d3809e0b0c0118463170a1dd43ce9287007a4934629846308be074c223837f159d074e22f845d15ba113457186691835013e01e82c3009e074c175929b249a314a175c1d300460bac161431186963112175c4af08c60bac1a58c7f167619a461542eb839630aa0e9c03d03a60bac23c83130622117c22e8383089a255a188c47906210cbe22f846108ba2ba42268ae6863b118c23090748627118c22f845d15b2113456b431188ba2b1a175c055009e0b0c01184af007a314c9428c97252a3ffc641875900063f7410dc2c718d9074e02782c3004619a461682c3004601541a58669095e306c94a8c2080ab00f4926404f858600f41e183b9078e0154027924d189501561e1924d189d013e01182c3084e00f402a804f249a042c620800306d1013e333846308be11749268b63063a11043cc8fdd1fbe013c5c28c44809f028c23184610f2a0c1462c84d5173229cc2c585970435008e01e810b0586118c22f8461009e317c65a802306ae331c1dc83c719422e1c95183491f0a12546458cd322da00ec19b8c730ee2132c3b383048047042c65a804f18be00f41758c730692322c0e9803b02160b0c231845f05fe0cdc5c3877500461e047e683a3092a4a3a175c10b0622334c0278c5f05d6118c22f846100760cdc3b8876722dd0bfe01d846308be0bfa188c10b196a013c62f846308be0bec5c38357198e0d24645803b05ff49f419e42eb8692322a0e9c357198d013e0858cb5058612cc01e810b03a631cc1758ca107aa000c645831507862e8c663400387aa0ddc1898915009e11f400142eb82160b0c25983bd062a0e8c645878106961d7c2f38cc683a7042c16184b3007a4a5483c8c8b1942074c66383170bcd074e22f845d08f21034560403d821600f40e98c5f196a0cac17f8cd283a7042c1938cd3033a0014608403d807a0c9c1928caf033a0014601403d83a600f40e9832106560cd463542dd9fba0b1a0e9c2c3095e0bac0e1846308c2074c62c82dd260a4a5463887590eba32247ee9015060a121c3f7832e83a70bfc0e942eb86220d0419282ea86830c448218c4e86230c4417fc2dd058612cc94a810b0682322c63982ff07860d2c663434189664a5498287590ebe3f743ce917918d20d2c9448c6c86230b740858311065631c46698335a60a0c5e81582c686230b0c25992950622118c22e838b06fa2b4216ec2c309664a5418f831705b90cbe1a58cc2862f0b0c188d29b069631fa16ec2c309664a5408582dd0ebe32d463f879d250e0b561a58ca882170b5408541138822044a175c32b18b2074e0ce800517ed042e1ac8335065e0b0c0ec834d062e0d8458f810b16c60d7462992810eea1dc43c0876703a6312c1dc83a283a712fc0e98c4108c611848bc830518b2131c7e841d3814645b41ea82eb0936127c24a8311075e0de420981d308f60fc219ac317058612cc94a832f062e042c0ec836105862c0419a83c306810cd619a834186ba2cc219ac46308be118422e82dd0eb21d7c7ee8fdf0efe1e7419a83a3087a121c593865b060a0bac590432f862e0d641b082c306ba313c259929b062a2cb218ec10d18350c5e0858359069a07641618c4516d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c14784851502e6017478592050c6201ec333925d0da62b1c8848a9080bb00ec1718c170192042402e86ed1fbe1b6c19d86df012a0ff411042bb96b20aec4a2410382060e5a0e7c349065907068208164815702ac8d341bf840e19e40b681a282433f5c1d88088823f2ec47f88860821f1a645cf40c9823e03241ab8db28193047c064835d1b7d032608f80c906be339a064cdb1039612c429882ef023e073c0908dbd0b3614349178cdf260a0b543ae8fcf080a03243778009021e36341208291037d04860e584b117861d74377819b058d047e08f8ce705ae36cc0e08dbf096236c40e5812083830b5c08f859503b20b746de840506560704104856d025622d44d542dd823e339c16b8db31b762f0c3b186f5033635dc4158d8d12ce36c216bc2f715f236fc2f08dbd0952048608f8ce71b7636c42b6812b0cda0b4c3fa81cd1b19047e1b08dbf03ae40446de834f1b6a14541ad8db31b7612c47dc8121116a199c08f84a109ee4342163cd77105636320e7cdb31b7e4c143ae90150ebe1f2416a8db105ae3ee409082411faa073c28a8cc9058e22d216bcdb31b7e4c143ae84b105aa101467386ef1b1a20ac6bb819b065636f216ac1c303b2075c0e68dbf1b62339c1598d8c859305a489a42c7930236d201ec0b5086e00f2161c4db06450ae626d8165013a410214ec61503f600b20efc4c303bd0216806831909c60212147c3f508090a261448c010a9625a2144c59309f509fe061914c84d340fc03b86d31049042e08583e084c30ae41cb423b89ae0e54916423187b20fca10dd2b70b6244f20ffc00503fd06160c2888883ff0e342cd859d07222cbc0ff41e38c5e22040e9c5fb179904968f38612809f23dc471804f11e5043e311861117b21c9c134410d847e04aa085c6750cf20984124400380060a3a06cc0031fc1029e00185ba812f000c3da407f8bb6178c2b9407d8372064a03bc3e107f501ae6fc8df680ab22040f1404f8d7a058c060826b00aa01dc3d38473009e23e403582d3217e23b2035c6cd02d20d54478842911d9013e2f7804e80ab058c473805511ce1d3c92c405584d6030438087350fca036405880a6809f2f84476403d8d82043c238402d896e05b425240238c460702001c0232016000a011c4c30045000e035834b012e00b45bb804f005a000c04b803d08c60dfc02a812500fe26da02ac04f00aa00b4035803d10ae01f403fc109195101f6001807f007a1eb43af879d08be117421f883317890156016806b069a32d2016c003007a01fc22f845d005a015403e8109021501f6035809700462d9c18f8777168e066c5ef8b8080ab01fc035809700aa0d345c383170f59015601e807f08c6117c230845d021210fc3cc879d1fba1d7c17a8481060900b6011823b000601ac03f8c07005a330c02a819718da25cc5ce402d8046130c03f82ef0656188c4e7400380fe01f41e28ca9077e325c0018c6d005a0434661402d80fe01f41e28ca9077e325c0018c6d00460cac311802d04fe0cd4118407d812e01fc5bd8b77076e2dc40018b67021a2e0403e82dd0f31000e001806a821b01fc25682fd1ffd01f6011809700fe2dec5bb82ef08be1174016865b088204345ae406b80d6025c01e807f08be117403e8c8316d604241e2810b887e1e743af82f080fb01ac01e807f25021dd47ef879d0eb201f4178803d25023f7c3ac809700fe042c0e98bc31701074e035807f05de074c011410b80d601fc1778023078a042c66181d3805a0cac311827f06d1042e5e1807e80fb025c03f803d19522ddc1e2833c80d7013c223806b009e118c22f837f08aa26ea035c04f08f2025c5bb829d0079013e027845f08ba2b0422f845d03a6013e231845d009e2b441be8ab4809f01ac1ae834b051201f4027807f007a041c1df8c2480fb086c085404f8436042c011806b089a0d741a58427007a01fc2e086950d221a3422e807d25422b8c1c08ae10586041c33887f90f9e30840278315095a15fa161c09700fe2dac0278b8680fb01ac2078411004611341ae834b0436025c03f803d08ba02d45b58b8725021de438f8235255e01f45a981cb17fa27840e68b4c853b041c6154289812e01fc01e8b6b170e12c494a406b80fe0bbc03584630702117410d89bd021a025c161406b843601fc17780230512070c16390e7067e0e0c1b484bd040e17a420e81470b6215cc1bd81a305920f744d28a3b0da60a7403542c988c211744aa41a3897a19e42a381a309490b1e10d846308ba26f4950810d012e01fc1778b5c85130a2410d809700fe0bbc231845d070626f408682c396ba4a82144c2c300fe0bbc1448397067e0da410d845d00d604344d7406b812e01fc177803d184201ac5ae82ff18590a2610d846308ba0df408589ff03b20a22086c097021a00f2161c03d00fe14c410d809705de118c22e8369067e26f49508b5d021b041c0868b7a8513025c01e8b870212331a10dc0971ff2086c1be928d04360df403f82ef08be11741b4833f158105fe2fc862102fe0f9a118c09700fe2e1c1e28cc68437117c22e846315ae025c58b41d388c60df456b418ba3a6060c4d2407f80fe0df410d803d012e062c03f81d308c6117c22e8b1715ad086e1c5807e83a72d8c1c5846308ba0df40e989bc824b112c075816b024901fe04b818b16c600f403f821b18a6) (ReplayFast.packedGroup 6 0x29e0ab8953038a4b4c4a686c124ce23540f888ed03ea0a7c2b081311292201c3d387a30e6a029c49081331226099c8ee40a78e760a9c31f80a7049617cc10a8731122504c6969894d038a07c447681f5053e24ec2b086d304f6499c46a815712a610e4098884709d6327a0f8d26711aa4b4c4a6815712a609240e241578bbe09ec0ab893a83bf001481f41c58526253a0aec3f300b9056e149892c82af461414783de82ab16640e2413182b6058c46d412f801a22143438453240a098425d82c2801b00340858f00801b151c0978555041a00341348632801b19d4006412f842608442a485531bfa19d429e410f8da60aba07bc5f5092a126c6008157114a25f490b40f18bea16fa026c52b00990356352869903bd030e369927480033ffc3b186f5020e315400090ba818304bc1ae8968816f02dc50580f11426058c06085ed01862864502822904e2171c1668be10f4e27b44eb825f0f1204cc8ac827f13c60e64507884b05a618dc227810e8187281406a80f11426030435e8609016e282c061827107ea27b436680f708a2192c16982d50d061a1485f8b2913ae176c0aa8a0104be08dc12b40f7818202dc505827113da182407883f501aa284c5078131073610a44f18f912496325206ac0b7141603042f680f11426058c213844d08e6281450787a70f1209fa060ca1701821b4c13d917f11e903060788a1325f227b205bc8f5016e00644f640b781e20b2c05b89ed14260adc88440b785a6030450c80b713da03544eb82630f762812078c38b13f1035606a8a170182286416980b713da2f6c3a687db0e961cec3a98709140a36dc07b40d58182286416980b713da427450240b7816e40fc0608a1905a609d413d89d7142e1f8c50240b79426281416980c1143210e40ad8229016a1e9c3d287010e0e22744f182d3016a04cc4eb8267016d030616980c101aa27b440a88f481ab0b2c2db8a13140a2f5c84f825f04c6278c8b989d68183281416b8a13142e0b4c05a80c113ae09ac06a87010e9e08bc0ae40c185ae284c3658a1701820b4c07892ad13da07c421882dd141d07c64c982ce81e3193489c9131246a04e407881f085bb0b5c50986cb0182192c09c8b4b11e90b5e50b82d3140a02d440f87a70f5e1c043aa925913da03544eb8275244223d206ac26b016d030616986050bf2275c50b80c104d603544f6822f0e9e1c045fa8a0481ab18144eb85f905a60b5406a8a1285ab285c13580c1196242fc502415d81aa27b207bc2d3143210ec4f686b910de05744f1863f113a2fac07b8670855f1a2c31a4247806a20ac370414583fe0e4498d828c801b1b1c00640e5819a091a01fc5f7007d011e0a280e480130024023428d800a101207ac0f508490a06165852284fb1a64307424d896e09f2072c0e701c904a60948c6e822b093408a4249855e057c21c8539051a1a3c65342198d9a2d5c3248680808f00540238860841318fc64841e195322f4c5244187892212640c38fc0801b177400641c58b1a00b20b9c2e913d5053e2c9828080f740fc0f04059a28206b47c3404b90221b1c2ef86a309b21ce2020c201080900d602c823f01922c142ca8359008200d41a684bf041215b403d814f1cbe05d401c804b013208d474c404b85be012a0a7c1c3047e03241e281c51cc605cc0a787a11cd208d42568e51013242ea0b9c03b038a08fc06483c505be05cc10c82351ca1086604c821880b32c141ac803500f62c1402c86e9019108262ad8ee480b339b42598035160a0d6402080b1116e3ff42b687630dea42ec0008058829f384c0e28e2480830d745824035960a0d7402e8b051a0e0d6410481c3069a34cc69c8d29006a032450d82331a6a349c1948d12806b34a46998d2d1a0e34e47fe87591fbe4bdc69780410a360ce41b5833b07fa3f741e184b302ea165425f824914fa491c8e9923f0be2053c6958d35099600d44bc8302849334a46998d2d1a0e34e47fe87591fbe4bdc020851b06760ff432d8d2f1ffa1d7c3ce87c90ec61bfc3ac8fdd016234cc1e184b30ada1b742228d130ba6121460a848908020f541818d2a84130d64694859503860d741038d33069a34b411f80c9078a15b4693812b0b520b5432d867905ae082412442d78a3601046948d3517861d643af8fdf0f3a0cec22283fd08da227c1c788d485ab08fc064835d1a6612f4103924723a6053c69a8235095a2c4468942c794223f1a028c05116c90ace1a68d9e851f042c81f837d03c1042e36684b5051e0764106854706ba042c27e86c3001a2d0a147c2db027e40fc90b8d6304c907862a882b30032155410685470d9a0b1c0f085db0cc10786366820d0a8e0b1c33a800d03c20a3a163c89b07c10ace00c8fc8844304f40a68fb5050505461fd805c80f73b740e28e6080bb01ec783901104a201740848f0880bb1014698807b1e0e073402e8e651dc60acc777407b80f60544777407b844210140848f0909d60c6c77b82e106b607346988e651dc601ec0ba8039047e08d40648e9b17fa0264373422182a249347774151880a070c0848f0909522f0c3ae81d7039a34c473286ef1dc504260ec840480f710147858f071a6212ac0e1835706920d647828ef91e12199c7f587c30de60e9c771405d880a070c179859b064e0d6c1a488910a1a05442848d3106ae0d6477c8e2b09b2)) (q (ReplayFast.packedGroup 6 0x11d41368393071e2aac1c7804d00460e4c8f1855f0026019c5ff8a2e80cf07dc01b4065871e0192026c39507260e3c5614037871e0e54026803707262b0a026c03700460e3c00c8393009a0e0c1c989a123c60194870855f155501961c98a8a806f00641c78395011a01940118037049210e40368a8c806f0e5401b89a30a72019a032c0230032019404792f9134d023e01180190726478c04683950b9211dc3d7875517de0e3c548408d811a4be400c89f0811b008c16988070f5e1d545ed8019071e279a03cc26f100e1e94383843921a6072440240678726478c1c1806700f209249688a9280f34b444f44067a5a2266a032c39500ca404c552404d9f0627da01bc2ab2025008e0488037056e001400c8067011e01e42028023065604c41ca820b1f562da2011c037000a024400c82b700ce023c03c840502ce27cc1c9839507e60fec0118131011a016c10581e916d20a4c0e5804d184e08fc0c190b70a562a52026c3d9025a02ac24f86c8804700dc002840507260fec04782b702ce27cc1ca802319be08ec3138cb902ee0454026812d01fa33241494079856e0e4c03c408f806e0adc002809100320e4c01a8079871e304a033c393071e023c05240478baa0a8436a403780ce01e409580471936059c2518005056e0d741a5838f011a019c0b381f701f20e4c02e8037253e0a645c5818f0936040a01bc1c313e62da43a281cd1f6600dc173404780ce01e464d838f072a019c0bc8129008e48b203cc38f13e6019c0bc8167094607dc1c9800502860fec07e83f3025201e411f82330e36039c1ea82b704a60a4a073c0e704ba17fc8ce80aa8287001415b805c81833f0c5b940a5806a304a049c0050d8e2d2c2ef83930182044409c832b0c9a0fcc0468093028602940a99056814b029450d808882a7177c0608111072a29ca0a1cb4b018204e4326864b221a050c82b929f1429050e052817905060902098c2b7048e3c4a089c23f13bd03f6002839307f6024c046814b01fa189c01680bb072a08cc7e7922d039a490c24b8b25038103f61c983f3046202ec05f80b1012208fc110834b06ba353441581cd012200644f98393056e2da4149922901fa072c61341058abe158451c410382260eca07ec395016e0b440b940af817a3f5c7f683f4815b15341c78005051e3c02045c51509960b8425487b105c23f7c36d83a1262649e2041c25915d61c6c88889e480ff1d5c93a824280df00e43738bbe80cb0e5405b89cd05522a92024c45906962992020c207097a062a012c07f037e0aca00bc005002a25d428640158da600b40208005205204f409f8065002a07d40fe8a73245a48bc044801703e6085c0b240158da60014814813d002a005c26e8191000e00941018fce804b00143699029027a005400b806514e500560029185002a00948318048804b00141018065207e46141cb8cdf0da640a409f813d0276010401681cd0482075c25d922d02f2020c1028765015a0092032c065005a0104044406580de00140168503230a010400a8065172228341f683b080df001401685030a0213f436990290276461402080150caa0a6c03791b7036606da037c50300cb0cac97880a6808312ec11c859b143607340ec86d3205204f486a9185207e008401680151fae029c0129205118a08144ce8031869614ba012c32b05860fcc66f8a9e802b410c100803106ae00140128203002a20b40458241020a07d4506920520c606c45c88057014d00c613d82fb0da612e410180150b9e0812016c023000a017400a823500610056081802d02aa00b425b859b0a0e136428683270046050c60c91cb0082001496b86cd049a14a40b282db027a119c0378015076a019411f8cf701fa2352037c02d0b361434193837d20220d1a020c00500460102018c59b005a001425b8b730fa100b62cd802d0262187c0188005205204ec81f810321aa080403785c102a6099c52f89870bbe088c53080a722461ad452080dd015d054e01681310062001481f806f04ce2942016c5df096e040c0028031040240fc30f9029027e00b42a785090276073411a829505720e5a016c03102060804053818509fa04c430f8031000a40a409f813b02b2040c86a820100de18542e084eb034a054c2ac802c82a713ac0fd912302a6099c466927714b2212c51f41a58b82099c4c48a631096088c8918a42830b040c0ec888682a715bc54b40af854e0822018c031042201bc1c780ae82070014011840480df1854002806f006213f4143406f800a12dc41782351f8500c630a861f000a008c25b8031030a054c0b6806f105e142466f84050516096c26d813d029a07cc0d685df0cb209f4081406f806201bc0d241858cc207b44ea406f800a008c30a840500de01940c2866e834b00c411a80050046101427e81f10c2a095c5e981ed034a05e45e341f18c2a187c00284b7053a07ec0f683f88063008c2d481f5006202be71d81308063008c2d481cd047e00c40f881ef09fa12dc0a986530c3e05b430a80230b5208d40bc80af075a0c8410d4031896e13f401185a903ea187c93681ed1ed200440a9816d053a194c1da823f004616a40ec81cd0262292411a80d700ea0c9c5f18deb1b4e376c0188d948263001409841f18712088a0aac4b716ca27940aa850682af0aec064413180460172097c1f7025d) (ReplayFast.packedGroup 6 0x2aa020c25f03c100de0bf9256804b0fa47e040198716002e0058037004a053a005c0370032070c01280410b2a00140058279006e0fec00c80250b2a070c03d8036803300dc012800b0b2a00640ec83ed0082098200cc1d9006e00940028019008209dc412401980a60b4c00c807782be084200cc02500a60e142ca80b70a6227d44fb89fb13fa171c00c405383b2165402d80250b2a29f4029826324ce19f42ca800500ee1012029c053000a1014012859500f7002c1f6804100ed014e012820f0b2a002c03d81ed03d60d341b0822f04ca014c1878bdd025501ee002807b0d3a07bc31b826e80f716540f981470ce64ae405540258496001416d813f0b2a042c15f86cd0aa20d74005802519f203841308265061a08ba012c5950aaa009403d400b8016021c0ec80410b51002e0ec80870b2a29f40d18283000a10143ea82f7210e002c1ae83b5109e029c1fa4087850a155404380ad0519021e2aa80870aa2151c002835d0b2a026c6fe8b4301c2136c27e8264815b02b41f842858aaa01ee2ca800500f602aa141c595000a076402d80ab05060a1403dc10b00f50a1619f837d0686181a141c1d906ba16541a68a7d097e48fc8924279818602aa107c595111d04961cd8124829f07640a7406b80d6100a043c595000a04fc04382db041d068e0ec826280831654020409b8b2a175c33a81a304f1018603083e6813342ec04c809a809f484414240038006013a026c00300990096001802484ff000c4af40a78006029a006c003001909f600182b0823f000c08f427980060aca085c00302150996001826480ef000c03b427780062bba068c00301a105260018148818f000c063427180062c32137c00316d909ae00188c882c3000c0b04269800610aa131c00320f5098600183e084bb000c1ff425980062ec212bc0031545093600189228497000c7804249800632fa123c00313b5090e00189268477000c94e423980061cda039c00300e508de001893a8463000c4a8420f8006083a117c003072d05c600181708447000c47d421b8006206210bc003102d084e00188f88423000c479420d8006239a105c00311ed082600188e2840f000c487420580062492100c00311c907fe001891c83ef000c48f41f1800624120f4c0031195074e001890c8393000c48341c7800623aa0e0c00311fd06fe001892a837b000c4ae41b78006250a0d9c00311f906c600188d48353000c4a941a5800624820cfc00312b5066600189348323000c4a0418b800625320c2c003120505de001890a82e7000c47741678006246a0b2c00312c50566001891082ab000c4684153800623320a1c00311bd04de00188da8263000c469412d80062462094c00312110496001892e822b000c4994111800624da084c00311ad041600188e08207000c49c40b3800624c204dc09b01663b1c72c88331a3504060ce801c81fb3b747748e5f1012349a07bcfb11429024e04982ec81bb00ec5d280f90a2a1d643ae8fdf202a0cec60683fd230d02ae001821280f31b3c2028bd520a607e40e94035872202ac0018929006a097c98a80dd000623a400188d301ee000c49e80790266247a07bc003006a0374139825f080a250c12f91810512250206ec20301b9039e0018928806b037410180e701ba000c474827903fe00d436b81fd0b1e1efc4c682910e61039e06e820301ba09d40e840dd800602ac49440d9800624f2055c0ab00060e4449e40aba21202ac165825f14da166c2fd8110815709b4001894308b610d41ca893a812700b44394091800624fa047c29b052a08d4440408d838e067a045c08b0dd9019e1398ac480cb14c42e086670d0e271200ec065003a035c03a401d811a08fc7a38067000600746a186e913de20ac73a8717011e2b34790408f864a3ce2046c1a90dd23d144f78003003a350c41587171cea145c01c8175047e3d1c0338c3105be023479982331d563ce42d383671e524c142468c430eb21484331865d0f62134406c408d877a2d82036c00311d1019e25984af1e420d647a24065800a3b9a026c8b121da32fa025c1cd17d100f61fa805c806f001408440238006084200cc9611839004e67f83e2800700140018013072600641c780032442004c2ef803680330e3c8c04013800a0e3c00c801300064884011803794da0172011c3930032004c1fd4019871e000c20280932445004e001809301ee012c00180931e05000e01b81f70026008c0268003007a006488486c10726478c03290c10f4e1ea43f287cf0726019c1c78a8e80cf13dc0928693081101961c991e3072a0e3c1c18999132210e4082920e807b000c01b8201071e29b2001c00304da000c01183930032478c0268013007a01941c78383133210e42b086c12182327c3d1819908ea30145434065871e0ad201ec00304be008c1c9801923c60134009897b1456099c50e803d144245cc0de8a2714522fcc149403d900e1e943ed870708720a9c137863f01ba0dcc44e90510a6e149c8244003871e008c00c804d0026000c27f8999087210dc54d4003802601343608023072600648f190c108b626645488a251e4e01942b0803d217e45a413b85fb020204dc00140658d820e4c8f190c10f4611d422d8a47144a2acc1c18a86809b004c0118019071e0e5456589b114d62a32009c01900ca0e0c02692fd0e96))) (q (q (ReplayFast.packedGroup 6 0x143c1e740398e8a0b9c01c803b1cc501ae195805480c702ac0e68ad503e50156002847900aa0fcc0af83fb047e030a02ac00508f2109c1f9805500bf08cc8064055802638ec22d80d8809f002c78b8ef51a723bec7ff87630dea0372026c09d1429005e136801380c60154056804d00be478c00b899f21821e9438387a30f1a013c08180b302aa1c2c06f815b01a6149c1218db70026099c0ac405f81ce03e400b8055015a01340a780790436085c1068103016609a423787a70f461ea43c1877b0f1a1f3c035807100f60df40df855f06660cc42c1858509de008c0ee80970116056c04d87150fce1bd402f810d1a11026e1ce85c50795022e192835701fe35847be808b00bd025e0a7820d00e201340278055015a03e407380790206005c059826908de1e8c3bd878d00f60bbc0ad837d037e0ccc3d487cf00d60b9c2af858509de077404b906d073a034c3f383ed021a343204bc15b01b6038c0ff81ad0fda0a5c1198235117101ee874813521d60df40df406b89ea14dc2c0401781ce0154026814f00d6005c081820d02aa058403c844f00e20df40df855f241e06740ad8435000a34ca00bc0f900460df400b406b80460df40358017809a478c02a814f00f208340aa8257037e157c9688017198101ae1fe8055015a01340a780f902c2086c10b8079041a040c5d381ff057a18fc1be805f037e1bb423b855f25a23f747ef87a3241e025c29b853318ce1dec27787b1112e0dc200bc15b00f213bc081853703ba086c00b8805109603cc2e2880280c700340274055809a0452027c04d022a01e43608163220a1e9c3d487e50f9e044427b827324b501361c580e6808700dc5278022803f1404296866121f5005e5d381fe8027056c0aa91d702b100260e18037000a002400b80430026006e08092268027010c5b481cb00a9002604d81c3003e010c009811f0d4a0d3c1af804d00d60e2c004901100f63ee43c280fb0cad004e002863b003e010c0e1814f02d205f431b84930d3a1b241af812680130d7c00f80430386006c08f8009000a070c08540098386007c1a7863b0026002434c804d23da2d1404440098232001400f804300360024035838b07ea004c1eb863920ae0c7c31d813902de3024044901100f6010c261804f01a9004e00f80430036002408c800500d60e2c1fa86390c760d6c808807b02ae004c097812d0d361a8c29c86850351006e035811906b601ec002863b20221aac34e86a50aea15c40f781490036055c097812d0a7248440d4401b803e070c1a7804d0c7647b400d82591852022200dc01f03860d3c02691ed0c7601ec021838b00c60fd4072801b0d0a02241d583d28293204c317412d80f6010c9144119800a0942035c1c3000a1014035860902320fea085d0d5006d01ae0c8800d038600dc00280170292015603d80431c9a48a2021c1190016010c02a800500d62c12039c10b109901ae00581c3006e005c0c94055838606ea022c2730259010e1af81c3007e07b401b804505b2010c597863b02d24044124800500aa076c821868700e6065403581a8832b06540ccc0c9116e06a2039c687058a06540804045838600fc0f580370086402c24a8491165e007c31d835f033201140399001011225ac0d54199838618ec01f81eb03da402c2488b2f105601f41278088802f070c00b419584e626520c9c101033a2ce208cc1c303be00da021c63b2012007c24881330232092411c823b00e6064c14d80430d4a07cc01f41199f7202241138005207e04cc80484950926007c14682c924ce18dc34c803f222606d408c80cd07e9035e07d8459007a035c6ff40e981d2023a0c7c35700ad060e829802d240905fe0ee803e804f0534013825a82db008405e415f802a1742017c1c3039a3b74774802f1cbd04b6133812c82bb0e2c01e415183f60df463e414f838600da0a4c1b70a7202420a3c1af071105160ee80228137070c01f4007800e026a048c0070121030600380c0802f001c00b40a7800e029a097c007038902de00380b68253001c13e4125800e3efa086c0070291031e00380c681ff001c1384053800e014a070c007050102b600385c88157001c91740a5800e4862043c007033d01e6003819880b7001c0944023800e008a01fc00700b500de00380aa806b021c36685af009d00be28b84b120321eb2007c377058d001e1c68005000e0e440e8800f006a001c10187d0801f0014003839102a1001e003827b0b36001c101800703fa1b3c8218195024a078a003c381000a49340ca802f001e38ec007859b0d9e163c002924d032a20ac1c880e1014a07e40f18bcd000e0572007c037000a166c1c880e10bf62f5461182990219001e0c6818f000e124487f800e806f166c03c81f90d9e163c01f8381005e00dc1c8800502f205ec0f190ff0306207400783f280f300342cd803f10560e440708005014a0f6c080403f800a29fa01bc59b006e001403c4037800a166c2c783490d9e18cc829816d098200fc41680ac801f1b3c0b680e10b2a063c0c68499000e003c008802b023600dc07f83b2824b2c54085c2350e6103860eb8144810b02147dd409b81562e9c011407b80f6070c131400d8bbe0014144809b001a225400a80ab025e008a03cc0790329034e09280b2815b1654322409b80321cba043d03d00f7034c005405384d6) (ReplayFast.packedGroup 6 0x8d412a804102f6076400d831b06ae00d200dc32500ba040472689170cda0d5c32b4001800e004400281d716d201040e6903f03b2070c12081a10042108c4ef8001009a3dec0d4803d07ea25bc00d8a70800329740004021800a00440e68241034205ec0eb81d9064a0174010801f1c9a00cc67b805700ca195a010c005000e00440e682410342010402e818f14b9004600380491656008401f832d002201cc0038049004200fc595832d0022001481f897f07e900460028007207e01f40388301002200ac02084e5093612442f2805119fe1b34025403f8042001c024800503b200fc192808709822e4c2f282db046a0d5c09e8082807f008426080070092001481f81d9064a0c0424d84991656043c15180812466179424e8cf723c20342010c00700922cac002903f03b2070c0e681d7048200fc10a805513be0cb41fa805902662764010804f04e6050c0de820506e60592027cb2b019203f40318ced009e01a40d881050b8e050a034c0b5020e06a40c580f30349018e162819880b32cac038830110ce00ac7224055864a07640038005207e01240e6824102f605e402a803f16560d5c04081cf0d0e0ec407780d680ab00fc59580710602219c008802b093613941f3822b07ea2d5c07a80d6808f011402e40439c9a040448b801b8cd2007a000c0c90e8a0004913400f8092001e0e681d700d60764006800502f2004c0a28007047e08cc319888100160e2c03d822117a60c9400780470201003e03491090499001e0a2801303b2001403581cd03ae003400380e90256109c02a838b04da01a422d824c800f05140bc81d9000a01ac0e681d7001a018c00783ed0716006c003808f08b2010c30b862100b1010e006800701f611640098121109e09b4021401b84860404034400f828a05e40bd81cd03ae01ac0ec800d000a060c319823500f6003c121801a80c705140bc817b03b2001403581cd001a016c1218651011e03b4045886b00a601d44c78235064a18ca02dc1cd0202016a01fc1dd007d008e0ee8022805f018c017409783ba04a2045c661005d021e0ee80ca805300a4017408590c600ba012c025005d02060ee8f6080ff0204017407d83ba138203dc7e1005d01e60f6802e80eb0624017407183ba0632035c01304da0e2c0b0801301c244240de8625010d01560eb89b2801f0cb485590bd001e0152034cd271cbe00747748edd177e12a48d6405b800a075c0e18d271cbe3ba41ab85170ada069a02cc15106d1015685580848087116c0c5403f8da6078a011c02302d2435481f803f00160fd40a080eb0085013616d896923d5012e2948646802b0054020404384ea010a024c1f5005d010e07b8f7a8083003481f90d503ea073436990290276023c369802f00e6029c0208105026e08a43d3873502a60604133915d0262211c0844041814e1b4c814813b00e6010411f807f0c66078c44088250016108419280c50cae094a020c0b500ea03241338167054e081a01dd1b9047e18ca017c1b3004600bc0bb92d30392058c01f800d03a600ec0f882c103d210e414f8229016a1e94383889d0096088a01dc023005e05dc00a86d30076061413d884680770a7c96981c917e6499c0f4402f805e07241c581b2805f06cc0b1805b0b660df40e04027860e0132010c44d0939007e0ce81971c9d00661c58015004600640f58021003e05c40a5816c803300541958183005a231401d85e10042003400c8027005d00ee0118037111a010a017c037002e090c16285b9005d009e013832b0716005400680370046060c01688c5084e00ec46e805c8077004c22d909b00b2011a013c015004600dc27e85010bf6009c0608147044a14b2010c021002a00b419588c5004640447b380c68043007c00a8023006e003401684fd0a0207ac0f28071004208cc4c7832b007617ec7e3871b06963ed201dc5e124da14fc116805d0026011c2dc8040803f404401680190bc2005404480370026008c0bc832b03060c841c5803b1782062c0248369003e109c1128a4908b50126009800d069606a413682c480774adc5da8e93019a16f2019c2f906a20282018cec91e6e3e747cd808d1d19002e1af803b00d201540bd823f004200141c5803300d6209c7eb800b009201541c5803107e9017e913805f03363c547898e9d011a39a202fce2d1c3a384c0468e2e801701540108033017a027c7eb823f0716002c006896919fd00ee02a8005071600cc0048037007611640068b8300be000a01dc055089a00141c5803300d6008411f8233104e3f5c01d80499102012201dc03f006e0e2c00483f5201a00ea034c0550716002c01981cd006e008411f823300d211649558bf1017901a67e9821880630c7c7eb83ed1fa6002c057811b0d461aac018403b83ea000a019c005017202ec01980230102087405f805508aa004c2278457022e04740358427016201a4123803a80d300dc0bd8233047e043405c80bb004602041f687571102307c06380f1037208f45ee81870bb20d14252403b88b609fc35c80688067115422b8117023a02ec05c80f900d6002493383f5000a08cc806803b007e02a40be904301021244253824500fa00cc5b482e70e8900ee07c9267047e0fd4119900d023a045c0fa81cd03aa0fd40358055201a002c0048b69064a0d2c08980390202245c62b8e4d0cd2)) (q (ReplayFast.packedGroup 5 0x6c0108001002e001c00682db02c6002c09f8015000616cc80e800f00f20042003c017000e002c010801502c616cc1be800e8023009c1fa4007802e006400d9267003e201c3d287070872008c00583ed014e001c05a889d23860044133813300250006000817e8047000403b40038002000a010c001016d007e00082d2803b0004202401b800200da00cc0010425005e0008210802b0004105401380020822008c0010401003e00081c680170004036400782e60006002800f039a075c0ec8001000e02442e8819109ee00747898d351cd2002c04b90d901b1002e5df871d0de61d849828ef306ae259c786400782f205ec002800f039a075c0ec8001001a002c0db8013028a00440498029000e349c7748e5f1dbe05d45df82e10e3a01bc3b08095260a01fc76e802f0076016a003c2ad054204c400381f680230004007800b0026036400681b701221ad491d87530f5608a411b400f800a003c81f8016801f000400b80490016019c04890d90321002e0028014800f05ac5e58233216d0006000802d00160014003800f00020064092823304aa0112007c00b000a00040e68019024a02242f0832b03424bc4139823080170014000832b00b9001e00080050032002c007817b02f2073410f80a503ce051401280c700a6136c3e8814d0146001a007c001000a0064092400b800200b40028019011207340bd8179024a087c05281e7028a009406384db010a1f445c8814d000f2a7c0ae4001800e003c0b4800124ce02ec002903f009218dc34d80110016008c1fa81d71f6a3fcc2168faf061603941f382a506010046003800f24ce0014000903f00920734119823f25ae0764160801104aa010c02f4011846608fc595923304ba00c2007c007001e09ec020400f800208fc0038005000207640e1800f039a05e411982551fae017c080801f0086393462b865b0d0e12bc0468a8100161f043e48273241a3b12007c0050002003c0bc88271fa6292c06780708003000400381692106001431b869b0092435496b903f03ae05e43998011046a18f40228db916ca00f418080e48023001c00081d702f21ccc64d8db9000a18dc34d90d525ae40fc0ec801104b60394021803c8023001400380010482075c09180eb025618dc34d90d5207e012459591ed246601841fa4001800a001c81f81d9038600440eb81cd02f605e40208b69000208d412a801b00420fd40158309207a0d2c02280c90e8a489c0838fb3007100ae1fa82350bca2e542d6802b0202393448b866d0cae0d2c6a68cfe80572da40648745244e041c7d98099077e32cc0cd8e28804308d412a80468037001400380110002) (ReplayFast.packedGroup 0 0xa006c81f8009003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27369 : (runProg 6 (evenMask 217) (s27369,get4 s27369 0) p27369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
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
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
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
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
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
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27369 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1222 88),(R Z5398 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2303,(R Z6474 u44 44),Z2303,Z2303⟩,⟨(R u127 Z3061 127),(R Z7164 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4492,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,Z5701,Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6612 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3225 u94 94),Z7453,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z679,(R (R Z4806 u8 8) u106 106),Z679,Z679⟩,⟨(R (R Z1788 u3 3) u36 36),Z6031,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2687,Z6929,Z2687,Z2687⟩,⟨Z3434,Z7675,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z922 20),Z5115,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6159,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7063 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3703,Z7793,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4024 u8 8) u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u90 Z1262 90),Z5443,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,(R Z6503 u94 94),Z2344,Z2344⟩,⟨Z3109,Z7322,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),Z4636,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z5747,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6667,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z7578 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,(R (R Z4842 u8 8) u106 106),Z715,Z715⟩,⟨(R u104 Z1850 104),Z6067,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2732 113),Z6968,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7694 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z1023,Z5144,Z1023,Z1023⟩,⟨Z2099,Z6282,Z2099,Z2099⟩,⟨(R u49 Z2914 49),(R Z7096 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3756,(R Z7847 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4187,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5594,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2372 u38 38),Z6535,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3137 63),Z7376,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4716,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5779 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6690,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z7608,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4866 u8 8) u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z6099,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R Z6988 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7728 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z1075 u81 81),(R Z5174 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,(R Z6330 u44 44),Z2146,Z2146⟩,⟨Z2965,Z7117,Z2965,Z2965⟩,Z3814⟩⟩,⟨⟨⟨Z281,Z4356,Z281,Z281⟩,⟨(R u20 Z1399 20),Z5649,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6564,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3186,Z7424,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z631 15),(R Z4767 u8 8),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5847 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6885,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,(R Z7637 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4902 u8 8),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6130,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2815 63),(R Z7027 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7756,Z3639,Z3639⟩⟩,⟨⟨(R Z1153 u24 24),Z5359,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2237,Z6434,Z2237,Z2237⟩,⟨(R u90 Z3006 90),Z7135,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3934 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5404,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2319,Z6480,Z2319,Z2319⟩,⟨Z3071,Z7168,Z3071,Z3071⟩⟩,⟨⟨Z349,(R Z4516 u36 36),Z349,Z349⟩,⟨Z1470,(R (R Z5710 u36 36) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6619,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u94 94),Z7466,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z689,(R Z4810 u8 8),Z689,Z689⟩,⟨Z1799,Z6042,Z1799,Z1799⟩,⟨(R Z2696 u84 84),Z6936,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3456,(R Z7680 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z962,Z5124,Z962,Z962⟩,⟨(R u104 Z2064 104),Z6164,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,Z7067,Z2886,Z2886⟩,⟨Z3719,(R Z7811 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1268 90),Z5459,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2349,(R (R Z6514 u44 44) u94 94),Z2349,Z2349⟩,⟨Z3115,Z7337,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1514,(R Z5763 u36 36),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R Z6675 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),(R Z7584 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4849 u8 8) u36 36),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1858,Z6080,Z1858,Z1858⟩,⟨(R u113 Z2743 113),Z6972,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R Z7702 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1048,(R Z5149 u36 36),Z1048,Z1048⟩,⟨Z2121,Z6298,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z7103,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3761,Z7852,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4288 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,(R Z5601 u106 106),Z1366,Z1366⟩,⟨Z2377,Z6546,Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z7392,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4752 u8 8),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5786 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6696,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3292 127),(R Z7623 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4883 u8 8) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6108,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2788,Z6992,Z2788,Z2788⟩,⟨Z3613,(R Z7732 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1086,Z5186,Z1086,Z1086⟩,⟨Z2156,Z6338,Z2156,Z2156⟩,⟨Z2979,(R Z7122 u94 94),Z2979,Z2979⟩,Z3823⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4428,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u20 Z1403 20),(R Z5656 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6571,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,Z7431,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4789 u8 8) u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6890 u94 94),Z2645,Z2645⟩,⟨Z3326,(R Z7641 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),Z5077,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),Z6136,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2834 127),Z7031,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,(R Z7760 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u88 Z1159 88),Z5365,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2273,Z6442,Z2273,Z2273⟩,⟨(R u63 Z3019 63),Z7144,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5411,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2328,Z6487,Z2328,Z2328⟩,⟨(R Z3094 u44 44),Z7172,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4572 u36 36),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1491,(R Z5716 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6628,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),(R Z7481 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R Z4827 u8 8),Z694,Z694⟩,⟨Z1812,Z6052,Z1812,Z1812⟩,⟨Z2700,Z6945,Z2700,Z2700⟩,⟨Z3463,Z7684,Z3463,Z3463⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5131 u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6242,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2897 104),Z7072,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3737,(R Z7833 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4132,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u90 Z1318 90),(R Z5470 u36 36),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2355,(R Z6521 u94 94),Z2355,Z2355⟩,⟨Z3120,(R Z7343 u94 94),Z3120,Z3120⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R Z1521 u26 26),(R Z5767 u36 36),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2547 49),(R Z6680 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z7589,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4854 u8 8),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6087,Z1885,Z1885⟩,⟨Z2753,(R Z6977 u44 44),Z2753,Z2753⟩,⟨Z3561,(R Z7711 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z1057,(R Z5154 u36 36),Z1057,Z1057⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7107 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4309,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z5613 u36 36),Z1382,Z1382⟩,⟨Z2384,(R Z6552 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3163 127),Z7411,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4757 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1630 u24 24),(R Z5819 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2608 49),Z6702,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3296 127),Z7627,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4887 u8 8) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1955 102),Z6118,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2796 102),Z6997,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨(R u88 Z1106 88),(R Z5317 u36 36),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2212 u44 44),Z6348,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2989 u26 26),(R Z7126 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3830⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4448,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u12 Z1413 12),(R (R Z5665 u36 36) u106 106),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6591,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3200,(R (R Z7439 u44 44) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4794 u8 8),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5870,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u20 Z2656 20),Z6898,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3376,Z7648,Z3376,Z3376⟩⟩,⟨⟨(R Z810 u76 76),Z5084,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1998 u40 40),Z6147,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),Z7035,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7764,Z3663,Z3663⟩⟩,⟨⟨Z1168,Z5372,Z1168,Z1168⟩,⟨(R Z2289 u106 106),(R Z6450 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3030 63),Z7150,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4007 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,Z5416,Z1254,Z1254⟩,⟨Z2340,(R Z6494 u94 94),Z2340,Z2340⟩,⟨Z3105,Z7304,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),(R Z4588 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),(R Z5736 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6660,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z7567 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R Z4836 u8 8),Z706,Z706⟩,⟨Z1817,(R Z6059 u94 94),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6963,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R Z7688 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z979 20),(R Z5138 u36 36),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z6255,Z2083,Z2083⟩,⟨(R u88 Z2903 88),Z7079,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3742,Z7841,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5487,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2364,(R Z6527 u94 94),Z2364,Z2364⟩,⟨Z3124,(R Z7352 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),Z4696,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1553,(R (R Z5772 u36 36) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R Z6685 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),Z7594,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4858 u8 8),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z6092,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z6981,Z2768,Z2768⟩,⟨Z3579,(R (R Z7724 u44 44) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R Z1070 u81 81),Z5166,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2142,Z6317,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R Z7113 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z4332 u36 36),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1390,Z5631,Z1390,Z1390⟩,⟨(R Z2397 u106 106),Z6559,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3175,Z7417,Z3175,Z3175⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z4763 u8 8),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u88 Z1652 88),Z5834,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2622 113),Z6708,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3300 127),Z7631,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R Z4897 u8 8),Z758,Z758⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6124,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2806,Z7008,Z2806,Z2806⟩,⟨Z3632,Z7746,Z3632,Z3632⟩⟩,⟨⟨(R u88 (R u82 Z1115 82) 88),Z5350,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨(R u90 Z2995 90),Z7131,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3845⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4468,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1427,(R Z5688 u106 106),Z1427,Z1427⟩,⟨(R u104 Z2491 104),Z6607,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3214,Z7445,Z3214,Z3214⟩⟩,⟨⟨Z671,(R Z4798 u8 8),Z671,Z671⟩,⟨(R u102 Z1751 102),Z5882,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2668 u36 36),Z6920,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3415,(R Z7662 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5090,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 Z2009 104),(R Z6152 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,(R Z7057 u94 94),Z2859,Z2859⟩,⟨Z3670,Z7768,Z3670,Z3670⟩⟩,⟨⟨(R u88 Z1212 88),(R Z5379 u36 36),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2293 u76 76),Z6456,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3050 127),Z7160,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1223 88),(R Z5399 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2312,(R Z6475 u44 44),Z2312,Z2312⟩,⟨(R u127 Z3062 127),(R Z7165 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4496,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1453,Z5704,Z1453,Z1453⟩,⟨(R u49 Z2510 49),Z6615,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u94 94),(R Z7463 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z684,(R Z4807 u8 8),Z684,Z684⟩,⟨(R (R Z1789 u3 3) u36 36),Z6032,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2690,Z6930,Z2690,Z2690⟩,⟨Z3437,Z7677,Z3437,Z3437⟩⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6160,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7064,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3710,Z7796,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1264 90),(R Z5444 u36 36),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,(R Z6504 u94 94),Z2345,Z2345⟩,⟨Z3111,Z7331,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z441 65),Z4640,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1508,Z5749,Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6668,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),(R Z7579 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4845 u8 8),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1852,Z6071,Z1852,Z1852⟩,⟨(R u113 Z2733 113),Z6969,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R Z7695 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z1025,Z5145,Z1025,Z1025⟩,⟨Z2104,Z6286,Z2104,Z2104⟩,⟨(R u49 Z2917 49),Z7097,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3758,(R Z7848 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5595,Z1341,Z1341⟩,⟨(R Z2373 u38 38),Z6536,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3139 63),Z7387,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4720,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5783 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6691,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3273 63),Z7611,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4867 u8 8) u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),Z6100,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),(R Z6989 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3596,(R Z7729 u94 94),Z3596,Z3596⟩⟩,⟨⟨Z1076,(R Z5176 u106 106),Z1076,Z1076⟩,⟨Z2153,Z6334,Z2153,Z2153⟩,⟨Z2966,(R Z7118 u94 94),Z2966,Z2966⟩,Z3816⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4360,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u12 Z1400 12),Z5651,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6566,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z7426,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4786 u8 8),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5849 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6886,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3323,(R (R Z7638 u44 44) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4903 u8 8),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z1967 102),Z6131,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2823 63),(R Z7028 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩,⟨⟨(R Z1154 u24 24),Z5360,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2238,Z6436,Z2238,Z2238⟩,⟨(R u90 Z3009 90),Z7136,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5405,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2321,Z6482,Z2321,Z2321⟩,⟨Z3073,Z7169,Z3073,Z3073⟩⟩,⟨⟨(R u88 Z382 88),(R Z4528 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1471,(R Z5713 u36 36),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6623,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z7467,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,(R Z4811 u8 8),Z690,Z690⟩,⟨Z1800,Z6043,Z1800,Z1800⟩,⟨(R Z2697 u84 84),Z6938,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3458,(R Z7681 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z963,Z5126,Z963,Z963⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6166,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 Z2891 104),Z7069,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3722,Z7814,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1287 u81 81),Z5463,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2351,(R (R Z6515 u44 44) u94 94),Z2351,Z2351⟩,⟨Z3116,(R Z7338 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z450 65),(R Z4660 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1515,(R Z5764 u36 36),Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R Z6676 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R Z7585 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4851 u8 8),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 Z1861 104),(R Z6082 u44 44),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2744 113),Z6973,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,(R Z7708 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1049,(R (R Z5150 u36 36) u106 106),Z1049,Z1049⟩,⟨Z2125,Z6302,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z7104,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,Z5604,Z1375,Z1375⟩,⟨Z2378,Z6547,Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z7394,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4753 u8 8),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z5787 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6697,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),(R Z7624 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4884 u8 8) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6110,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2790,Z6993,Z2790,Z2790⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩,⟨⟨Z1096,Z5189,Z1096,Z1096⟩,⟨(R Z2157 u44 44),Z6342,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2986,(R (R Z7123 u44 44) u94 94),Z2986,Z2986⟩,Z3826⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4432 u36 36),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u12 Z1404 12),Z5661,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6583 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,Z7432,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4791 u8 8),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6891,Z2647,Z2647⟩,⟨Z3327,(R Z7642 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),(R Z5078 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6139,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z7032,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R Z7761 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u88 Z1161 88),Z5369,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2274,Z6444,Z2274,Z2274⟩,⟨(R u63 Z3023 63),(R Z7147 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3992 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5412,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2331,Z6488,Z2331,Z2331⟩,⟨(R Z3096 u44 44),Z7295,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4576 u36 36),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1493,Z5731,Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6654 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R Z7482 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R Z4831 u8 8) u106 106),Z695,Z695⟩,⟨Z1813,Z6054,Z1813,Z1813⟩,⟨(R u49 Z2701 49),Z6959,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,Z7685,Z3465,Z3465⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5135,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6246,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2898 88),Z7074,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3738,(R Z7835 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5471 u36 36),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2358,(R Z6522 u94 94),Z2358,Z2358⟩,⟨Z3121,(R (R Z7348 u44 44) u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z460 12),Z4680,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1522 u26 26),(R (R Z5769 u36 36) u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2549 49),(R Z6682 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z7591,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4855 u8 8),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,Z6088,Z1886,Z1886⟩,⟨Z2755,Z6978,Z2755,Z2755⟩,⟨Z3572,(R Z7720 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1058,(R Z5155 u36 36),Z1058,Z1058⟩,⟨(R Z2134 u106 106),Z6311,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z7108,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨Z244,Z4311,Z244,Z244⟩,⟨Z1387,(R Z5614 u36 36),Z1387,Z1387⟩,⟨(R u102 Z2388 102),Z6555,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3164 127),(R Z7412 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R (R Z4758 u8 8) u36 36),(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R Z1631 u24 24),(R Z5822 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),Z6703,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),Z7628,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4888 u8 8) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1959 102),Z6119,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2797,Z6998,Z2797,Z2797⟩,⟨Z3618,(R Z7743 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u82 Z1108 82),Z5340,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2214 u44 44),Z6402,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2990 u26 26),(R Z7127 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3831⟩⟩,⟨⟨⟨Z294,Z4452,Z294,Z294⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5668 u36 36),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2477 u44 44),Z6595,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3201,(R Z7440 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4795 u8 8),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5871,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2658,Z6899,Z2658,Z2658⟩,⟨Z3378,Z7649,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5085,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),Z6148,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z7036,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7765,Z3665,Z3665⟩⟩,⟨⟨Z1181,(R Z5374 u36 36),Z1181,Z1181⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6452 u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4008 u8 8),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1257 u26 26),Z5417,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2341,(R Z6495 u94 94),Z2341,Z2341⟩,⟨Z3106,Z7305,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),(R Z4624 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u94 94),(R Z5737 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6662,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z7573 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4837 u8 8),Z708,Z708⟩,⟨(R u104 Z1845 104),(R Z6060 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2719 49),Z6965,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7689 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z5140,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7080,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3745,(R Z7844 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5587,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2367,(R Z6528 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3125 63),Z7356,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4700,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6686 u44 44),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3269 63),Z7595,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4861 u8 8) u36 36) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z6094,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6982 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R (R Z7725 u44 44) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z1071 u81 81),Z5167,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2143,Z6318,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z7114,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4340,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1392,(R Z5635 u106 106),Z1392,Z1392⟩,⟨Z2401,Z6560,Z2401,Z2401⟩,⟨Z3177,(R Z7418 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4764 u8 8),Z618,Z618⟩,⟨(R Z1655 u94 94),Z5837,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2623 113),Z6710,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z7632,Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4898 u8 8),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6126 u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2808 63),Z7013,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3633,Z7747,Z3633,Z3633⟩⟩,⟨⟨(R u82 Z1121 82),Z5351,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨(R u90 Z2998 90),(R Z7132 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3847⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4476 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1433 90),(R Z5689 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u104 Z2497 104),Z6608,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3215,(R Z7448 u44 44),Z3215,Z3215⟩⟩,⟨⟨Z676,(R Z4801 u8 8),Z676,Z676⟩,⟨(R Z1762 u106 106),(R Z5935 u44 44),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R Z6921 u94 94),Z2678,Z2678⟩,⟨Z3417,Z7666,Z3417,Z3417⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5091,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨Z2860,Z7058,Z2860,Z2860⟩,⟨Z3680,(R Z7782 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R u88 Z1216 88),(R Z5380 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6464,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3051 127),Z7161,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3885,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u88 Z1224 88),(R Z5400 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2313,(R Z6476 u44 44),Z2313,Z2313⟩,⟨(R u127 Z3063 127),(R Z7166 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4500,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1454,Z5707,Z1454,Z1454⟩,⟨(R u49 Z2511 49),Z6616,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),Z7464,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z685,(R Z4808 u8 8),Z685,Z685⟩,⟨(R Z1791 u3 3),Z6038,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2694,Z6931,Z2694,Z2694⟩,⟨Z3451,(R Z7678 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z960,(R Z5117 u36 36),Z960,Z960⟩,⟨(R u104 Z2062 104),Z6162,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7065,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3716,Z7804,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4032 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u90 Z1265 90),(R Z5454 u36 36),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,(R Z6511 u94 94),Z2347,Z2347⟩,⟨Z3113,(R Z7332 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,Z5751,Z1509,Z1509⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6672,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3254 127),(R Z7580 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R Z4847 u8 8),Z719,Z719⟩,⟨(R u104 Z1855 104),Z6078,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2738 113),Z6970,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7696 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z1038,Z5146,Z1038,Z1038⟩,⟨Z2107,Z6290,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z7850,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4264,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,Z5597,Z1343,Z1343⟩,⟨(R Z2374 u38 38),Z6539,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3140 63),(R Z7389 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4724,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5784 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6692,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3274 63),(R Z7618 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4876 u8 8) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1907 102),Z6106,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2781,(R Z6990 u94 94),Z2781,Z2781⟩,⟨Z3602,(R Z7730 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨Z2154,Z6335,Z2154,Z2154⟩,⟨Z2971,(R Z7119 u94 94),Z2971,Z2971⟩,Z3817⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4368,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1401,Z5652,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6567,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3190,(R Z7429 u44 44),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z645 79),(R Z4787 u8 8),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6888,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R Z7639 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),Z5075,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),Z6132,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),(R Z7029 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩,⟨⟨(R u88 Z1156 88),Z5361,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2240,Z6438,Z2240,Z2240⟩,⟨(R Z3012 u106 106),Z7142,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5408,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2326,Z6484,Z2326,Z2326⟩,⟨Z3082,Z7170,Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4548,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1473,(R Z5714 u36 36),Z1473,Z1473⟩,⟨(R u49 Z2522 49),Z6624,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3235 63),(R Z7479 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,(R Z4812 u8 8),Z691,Z691⟩,⟨Z1808,Z6044,Z1808,Z1808⟩,⟨(R Z2698 u84 84),(R Z6941 u44 44),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3460,Z7682,Z3460,Z3460⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5127,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6168,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2892 88),Z7070,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3733,Z7816,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5465 u36 36),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2352,(R Z6519 u94 94),Z2352,Z2352⟩,⟨Z3117,Z7341,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z452 65),(R Z4664 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,(R Z5765 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6678 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R Z7586 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4852 u8 8) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1868 u68 68),(R Z6083 u44 44),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2745 113),Z6974,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R Z7709 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1051,(R Z5152 u36 36),Z1051,Z1051⟩,⟨(R Z2130 u106 106),Z6304,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z7105,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4300,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,Z5606,Z1376,Z1376⟩,⟨(R u102 Z2382 102),Z6548,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),Z7395,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4755 u8 8),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),(R Z5817 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6699,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),(R Z7625 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4885 u8 8) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6111,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2793 102),Z6995,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3615,(R Z7736 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u88 (R u82 Z1103 82) 88),Z5191,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨(R Z2987 u26 26),(R Z7124 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3828⟩⟩,⟨⟨⟨Z290,Z4440,Z290,Z290⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5662,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2454,Z6587,Z2454,Z2454⟩,⟨Z3197,Z7433,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4792 u8 8) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6895,Z2652,Z2652⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z792 79),Z5080,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z7033,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,(R Z7762 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u88 Z1162 88),Z5370,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2276,Z6446,Z2276,Z2276⟩,⟨(R u63 Z3024 63),Z7148,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4000 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5414,Z1235,Z1235⟩,⟨Z2338,Z6490,Z2338,Z2338⟩,⟨Z3099,(R Z7296 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z406,(R Z4580 u36 36),Z406,Z406⟩,⟨(R Z1494 u94 94),(R Z5733 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6656 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z7485,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,(R Z4834 u8 8),Z702,Z702⟩,⟨Z1814,Z6056,Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R Z6960 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z7686,Z3467,Z3467⟩⟩,⟨⟨(R Z969 u81 81),Z5136,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6250 u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7077 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3739,(R Z7836 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4144,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5472 u36 36),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2360,(R Z6525 u94 94),Z2360,Z2360⟩,⟨Z3122,(R Z7350 u94 94),Z3122,Z3122⟩⟩,⟨⟨(R u12 Z472 12),Z4684,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1523 u26 26),(R (R Z5770 u36 36) u106 106),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2568 113),(R Z6683 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R Z7592 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4856 u8 8),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z6090,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2762,Z6979,Z2762,Z2762⟩,⟨Z3575,(R Z7722 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1063,(R Z5156 u36 36),Z1063,Z1063⟩,⟨Z2135,Z6312,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z7110,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩,⟨⟨⟨Z247,Z4312,Z247,Z247⟩,⟨Z1388,(R Z5615 u36 36),Z1388,Z1388⟩,⟨(R u102 Z2389 102),Z6556,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3165 127),Z7413,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 (R u4 Z576 4) 12),(R (R Z4761 u8 8) u106 106),(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨(R u88 Z1649 88),Z5824,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),Z6706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),Z7629,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4890 u8 8),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),Z6120,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),Z6999,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3619,Z7744,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1109 82),Z5341,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2217,(R Z6406 u94 94),Z2217,Z2217⟩,⟨(R Z2991 u26 26),Z7128,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3832⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4456,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1421 90),(R Z5669 u36 36),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2478 u40 40),Z6599,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,(R Z7441 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R Z4796 u8 8),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1736 u2 2) u36 36),Z5872,(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R u20 Z2660 20),Z6900,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3380,Z7651,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5086,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6150 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z7055,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,Z7766,Z3666,Z3666⟩⟩,⟨⟨(R u88 Z1210 88),(R (R Z5375 u36 36) u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6454,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3045 127),(R Z7158 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z4012 u8 8) u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1259 u26 26),Z5432,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R Z6496 u94 94),Z2342,Z2342⟩,⟨Z3107,Z7320,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1502,Z5743,Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z6664,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7575,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R Z4838 u8 8),Z710,Z710⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u113 Z2727 113),(R Z6966 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R (R Z7692 u44 44) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u20 (R u4 Z990 4) 20),(R Z5141 u106 106),(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨Z2089,Z6279,Z2089,Z2089⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7081,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3746,(R Z7845 u44 44),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4176,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1330 90),(R Z5588 u36 36),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2369 u38 38),(R Z6531 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3127 63),(R Z7357 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4708,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5775 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6687 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),Z7596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4864 u8 8) u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z6095,Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R Z6984 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,(R (R Z7726 u44 44) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R Z1072 u81 81),Z5168,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2144,Z6319,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z7115,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4344 u106 106),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1393,(R Z5636 u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6562,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,Z7422,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4765 u8 8),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5843 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z6711,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R Z7633 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R Z4899 u8 8),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6127 u94 94),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2811 63),Z7015,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R Z7754 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z1129,Z5352,Z1129,Z1129⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨Z3002,Z7133,Z3002,Z3002⟩,Z3848⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4484,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5692 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u104 Z2498 104),(R Z6610 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3220,Z7449,Z3220,Z3220⟩⟩,⟨⟨Z677,(R (R Z4803 u8 8) u36 36),Z677,Z677⟩,⟨Z1765,Z5942,Z1765,Z1765⟩,⟨Z2681,Z6922,Z2681,Z2681⟩,⟨Z3418,(R Z7673 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5092 u36 36),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6156,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2870,Z7060,Z2870,Z2870⟩,⟨Z3686,(R Z7787 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u88 Z1217 88),(R Z5381 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z7162,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1228 88),(R Z5402 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2318,Z6479,Z2318,Z2318⟩,⟨Z3068,Z7167,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1456,(R Z5709 u36 36),Z1456,Z1456⟩,⟨(R u49 Z2514 49),Z6618,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3228 u94 94),Z7465,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z688,(R Z4809 u8 8),Z688,Z688⟩,⟨Z1796,Z6039,Z1796,Z1796⟩,⟨(R Z2695 u84 84),Z6934,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3452,(R Z7679 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z961,Z5123,Z961,Z961⟩,⟨(R u104 Z2063 104),Z6163,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7066,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3718,(R Z7809 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1267 90),Z5458,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,(R Z6512 u94 94),Z2348,Z2348⟩,⟨Z3114,Z7333,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z447 65),(R Z4652 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z5761 u36 36) u106 106),Z1510,Z1510⟩,⟨Z2541,(R Z6674 u44 44),Z2541,Z2541⟩,⟨(R u127 Z3255 127),(R (R Z7583 u44 44) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4848 u8 8),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1856 104),Z6079,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),(R Z6971 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R Z7697 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z1046,Z5147,Z1046,Z1046⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z7102 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3760,Z7851,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4276 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R Z5598 u36 36),Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6540,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3151 127),(R Z7390 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4728,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5785 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6695,Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z7621,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4879 u8 8),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z6107,Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R Z6991 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3604,(R Z7731 u94 94),Z3604,Z3604⟩⟩,⟨⟨Z1085,Z5183,Z1085,Z1085⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨Z2977,(R Z7120 u94 94),Z2977,Z2977⟩,Z3820⟩⟩,⟨⟨⟨Z287,Z4424,Z287,Z287⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5653 u36 36),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6568,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,Z7430,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4788 u8 8),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6889,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,(R Z7640 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),Z5076,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z6135,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2829,(R Z7030 u44 44),Z2829,Z2829⟩,⟨Z3644,(R Z7759 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u88 Z1158 88),(R Z5363 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,⟨Z3018,Z7143,Z3018,Z3018⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1232 88),Z5409,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2327,Z6486,Z2327,Z2327⟩,⟨Z3086,Z7171,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4564 u36 36) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1490,(R Z5715 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6627,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R Z7480 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4826 u8 8),Z693,Z693⟩,⟨Z1809,Z6050,Z1809,Z1809⟩,⟨(R Z2699 u84 84),Z6943,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3462,Z7683,Z3462,Z3462⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5128 u36 36),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6234,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7071 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3735,Z7817,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1317 90),(R Z5469 u36 36),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2354,(R Z6520 u94 94),Z2354,Z2354⟩,⟨Z3119,Z7342,Z3119,Z3119⟩⟩,⟨⟨Z455,(R Z4672 u106 106),Z455,Z455⟩,⟨Z1520,(R Z5766 u36 36),Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R Z6679 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R Z7587 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4853 u8 8),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z6084 u44 44),Z1871,Z1871⟩,⟨Z2750,Z6976,Z2750,Z2750⟩,⟨Z3560,(R Z7710 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z1053,(R Z5153 u36 36),Z1053,Z1053⟩,⟨(R Z2131 u106 106),(R Z6306 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4304,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z5607,Z1381,Z1381⟩,⟨(R u102 Z2383 102),(R Z6551 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z7396,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4756 u8 8),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,(R Z5818 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2607 49),Z6700,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),(R Z7626 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4886 u8 8) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6112,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2795 102),(R Z6996 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3616,Z7739,Z3616,Z3616⟩⟩,⟨⟨(R u88 Z1105 88),Z5192,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2210 u44 44),Z6346,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2988 u26 26),(R Z7125 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4444 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u20 Z1412 20),(R Z5664 u36 36),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6588,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3198,(R Z7436 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4793 u8 8),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨(R u20 Z2654 20),(R Z6896 u44 44),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3375,(R Z7647 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z794 79),Z5083,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1990,Z6146,Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z7034,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7763,Z3661,Z3661⟩⟩,⟨⟨(R u88 Z1165 88),Z5371,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2285,Z6448,Z2285,Z2285⟩,⟨(R u63 Z3025 63),Z7149,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4005 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1248,Z5415,Z1248,Z1248⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨Z3100,Z7299,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),(R Z4584 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1495 u94 94),(R Z5734 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),Z6659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z7486,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,(R Z4835 u8 8),Z704,Z704⟩,⟨Z1815,(R Z6058 u94 94),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6961,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,Z7687,Z3510,Z3510⟩⟩,⟨⟨(R u20 (R u4 Z978 4) 20),Z5137,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨(R u104 Z2081 104),Z6254,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2902 104),Z7078,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3741,Z7839,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4164 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1324 90),Z5486,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2361,(R Z6526 u94 94),Z2361,Z2361⟩,⟨Z3123,(R Z7351 u94 94),Z3123,Z3123⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z4692,(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R Z1525 u26 26),(R (R Z5771 u36 36) u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2569 113),(R Z6684 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),Z7593,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4857 u8 8),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),Z6091,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6980,Z2764,Z2764⟩,⟨Z3578,(R (R Z7723 u44 44) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1064,(R Z5165 u106 106),Z1064,Z1064⟩,⟨Z2141,Z6314,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩,⟨⟨⟨Z255,Z4320,Z255,Z255⟩,⟨Z1389,(R Z5616 u36 36),Z1389,Z1389⟩,⟨(R u102 Z2394 102),Z6558,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3166 127),Z7415,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),(R Z4762 u8 8),(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u88 Z1650 88),Z5828,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2621 113),Z6707,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3299 127),Z7630,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4894 u8 8),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6122,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2801,Z7000,Z2801,Z2801⟩,⟨Z3620,Z7745,Z3620,Z3620⟩⟩,⟨⟨(R u88 (R u82 Z1114 82) 88),Z5349,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨Z2218,(R Z6408 u94 94),Z2218,Z2218⟩,⟨Z2992,Z7129,Z2992,Z2992⟩,Z3842⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4460,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1424 90),(R Z5671 u36 36),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6600,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3209,(R Z7442 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z669,(R Z4797 u8 8),Z669,Z669⟩,⟨(R (R Z1737 u2 2) u38 38),Z5879,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u20 Z2665 20),Z6917,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3412,(R Z7655 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5087,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z6151 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z7056,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,Z7767,Z3668,Z3668⟩⟩,⟨⟨(R u88 Z1211 88),(R Z5378 u36 36),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6455,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4020 u8 8),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1260 u26 26),Z5442,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z6498 u94 94),Z2343,Z2343⟩,⟨Z3108,(R Z7321 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z434 65),Z4632,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5746,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6666,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7577,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R (R Z4839 u8 8) u36 36),Z712,Z712⟩,⟨(R u104 Z1849 104),Z6063,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2731 113),Z6967,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R Z7693 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5143,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2096,Z6280,Z2096,Z2096⟩,⟨Z2912,Z7095,Z2912,Z2912⟩,⟨Z3747,(R Z7846 u44 44),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4180,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5590,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2370 u38 38),(R Z6532 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3128 63),Z7361,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5778 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6688 u44 44),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3271 63),Z7603,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4865 u8 8) u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z6098,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),(R (R Z6987 u44 44) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R Z7727 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R Z1074 u81 81),(R Z5173 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2145,Z6328,Z2145,Z2145⟩,⟨Z2961,Z7116,Z2961,Z2961⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u8 8) u38 38),Z4352,(R (R (R Z273 u2 2) u8 8) u38 38),(R (R (R Z273 u2 2) u8 8) u38 38)⟩,⟨Z1394,Z5647,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6563,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,(R Z7423 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),(R Z4766 u8 8),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5846 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6712,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R Z7634 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4900 u8 8),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6128 u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),Z7026,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩,⟨⟨Z1148,(R Z5353 u36 36),Z1148,Z1148⟩,⟨Z2236,(R Z6430 u44 44),Z2236,Z2236⟩,⟨(R u90 Z3004 90),Z7134,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3849⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4488 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,Z5698,Z1447,Z1447⟩,⟨Z2503,(R Z6611 u44 44),Z2503,Z2503⟩,⟨Z3224,Z7452,Z3224,Z3224⟩⟩,⟨⟨Z678,(R Z4805 u8 8),Z678,Z678⟩,⟨(R (R Z1787 u3 3) u36 36),Z6030,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2684,(R Z6927 u44 44),Z2684,Z2684⟩,⟨Z3420,Z7674,Z3420,Z3420⟩⟩,⟨⟨Z917,Z5101,Z917,Z917⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6158,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2880 u40 40),Z7062,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3697,(R Z7790 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u88 Z1218 88),Z5393,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R Z7163 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27369 ok27369)
