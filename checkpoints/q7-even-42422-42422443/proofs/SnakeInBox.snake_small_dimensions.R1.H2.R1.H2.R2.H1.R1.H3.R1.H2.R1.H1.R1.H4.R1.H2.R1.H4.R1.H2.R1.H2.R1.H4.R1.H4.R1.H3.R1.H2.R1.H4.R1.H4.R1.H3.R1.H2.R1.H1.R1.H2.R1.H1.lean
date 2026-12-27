import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 7305793440084505690132) (lf 57349)) (node (lf 1826967) (lf 136347495284752) (lf 9003074085033454960744) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 109963377115190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 1188959098322862084) (lf 3187075) (lf 7453313361573549899818) (lf 1188959098322862084)) (node (lf 61026049810471) (lf 123155503644718) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007189) (lf 8265123242996786741326) (lf 2007189) (lf 2007189)) (node (lf 113643749955258445950943288) (lf 1099008059235991647) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 98966986522652) (lf 8560136028093227171896) (lf 1543675923)) (node (lf 66524816023607) (lf 98966515859484) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 1098955282677751820) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 9002893888271801679880) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278484) (lf 13422321728) (lf 7453376426261984362564) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 102259682132014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032805) (lf 891817741525762098) (lf 8121032805) (lf 8121032805)) (node (lf 3490077) (lf 882782498684698636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3277139) (lf 945870280889876500) (lf 1335431)) (node (lf 1466531) (lf 102258876825616) (lf 1466531) (lf 1466531)) (node (lf 1495254455082893380) (lf 1008908577555447866) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1675407238955417700) (lf 1098987168514957382) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5033271307) (lf 10939367491) (lf 114360618516522) (lf 5033271307)) (node (lf 102816619585683) (lf 109963377836086) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 1004384089891045384) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 7231790284410349322248) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 1134992876326379548) (lf 9002902921859335503928) (lf 7748434236364146507923)) (node (lf 1531963) (lf 981883685282988060) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1062924286098604040) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 117660831105100) (lf 1062963874422947908) (lf 12550627467)) (node (lf 1459221259480481796) (lf 136347495530542) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 909828286174543928) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 1098992667683880972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3473761) (lf 6936804525309719674918) (lf 172037)) (node (lf 1515687) (lf 138551887888400) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125297862) (lf 1117012562409111616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298276040563618513076) (lf 13960208472) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42333143932939) (lf 117660831105040) (lf 7748515314347014651954) (lf 42333143932939)) (node (lf 134702859493557) (lf 113259898847296) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844702937114) (lf 1004418174752014344) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 70926889558125) (lf 8707628889501600137224) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537345173) (lf 136352529055790) (lf 1098979471933505592) (lf 10537345173)) (node (lf 7010609527555859234970) (lf 1134992876326354972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 860261) (lf 1004396186532397094) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 6936723446222775697420) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 8560235114981610897478) (lf 86322065875085)) (node (lf 113812943986823) (lf 1116994974249844794) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792478797) (lf 891817742196850748) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 9002758786880050085908) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 7453376409769309945894) (lf 2617434119)) (node (lf 1342130966965346314) (lf 109961633005596) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470404365078690807826) (lf 1117012567778066522) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 1062972121699680338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723147) (lf 10939990080) (lf 945870282903142450) (lf 5301723147)) (node (lf 30239992635415) (lf 123155503644748) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072733) (lf 860280996711710732) (lf 2072733) (lf 2072733)) (node (lf 16980549869) (lf 828737104132898824) (lf 16980549869) (lf 16980549869))) (node (node (lf 14429659287) (lf 123157382692931) (lf 7748542341442337062972) (lf 14429659287)) (node (lf 12685107357) (lf 8265105201110486532124) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 1062940778773078054) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 8560117989505461846028) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 123155503644688) (lf 9003074068540780544074) (lf 778273)) (node (lf 114912455614601) (lf 117659824472140) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 945863679390810175) (lf 7449976937) (lf 7449976937)) (node (lf 3408193) (lf 7453313349478921994260) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 882786896731209748) (lf 155655)) (node (lf 2214830097) (lf 12080119824) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 1008916279908368438) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 122609506762822) (lf 16443662515) (lf 16443662515))) (node (node (lf 145136608681988) (lf 3416479) (lf 846770194340085802) (lf 145136608681988)) (node (lf 1466419) (lf 102266662223930) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 9298140915524447191126) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 6789032397843495747592) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422773267) (lf 85766403784732) (lf 7453367412465659838520) (lf 3422773267)) (node (lf 171531867463734) (lf 927827290380156956) (lf 171531867463734) (lf 171531867463734)) (node (lf 843877) (lf 801722103908155412) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 936859782294880264) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 123156241842240) (lf 8560181070686570725444) (lf 1269787)) (node (lf 565315) (lf 1135009369000722478) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 1044940128856637490) (lf 15638257865) (lf 15638257865)) (node (lf 3473695) (lf 7453376395475658784780) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3178841) (lf 1098992668220751892) (lf 1597579)) (node (lf 19596607492) (lf 13422297104) (lf 19596607492) (lf 19596607492)) (node (lf 61028197556295) (lf 9298276008120105762874) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 945866978798223434) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403029131) (lf 107212852920336) (lf 8560235099588448108586) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 981884784526180406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 860288693024784392) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803))) (node (node (lf 151734483853330) (lf 102265520603182) (lf 8707773031077955321912) (lf 151734483853330)) (node (lf 67624059232299) (lf 6863008536317934354460) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 945860935041040404) (lf 1892547) (lf 1892547)) (node (lf 1056865) (lf 9003074032256896827400) (lf 1056865) (lf 1056865))) (node (node (lf 1286173) (lf 136352529055820) (lf 8707809066472044118084) (lf 1286173)) (node (lf 15369543813) (lf 1135043453861691438) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 1004418177973239864) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 1062926485121859596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 7305757421183091310630) (lf 10000343173)) (node (lf 15637880999) (lf 1135020364117164048) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092016033906830) (lf 113263120072780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 127558315802728) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 136352529055760) (lf 9002893911361545863218) (lf 9887797105876965343236)) (node (lf 1098981675520925874) (lf 136349643374656) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698504347) (lf 1044909887320481800) (lf 14698504347) (lf 14698504347)) (node (lf 114852675792889672658419772) (lf 7453286321284087955464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626117) (lf 100067638272054) (lf 7453367414664683094076) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 1117002669220626460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 846767995786592294) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 747674509863337996) (lf 3350935) (lf 3350935))) (node (node (lf 12684861595) (lf 1135043458626453624) (lf 8707908146763358076998) (lf 12684861595)) (node (lf 127008023109831) (lf 113261777895488) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 1044940129527726140) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 9002776801278559600660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9002902911963730853926) (lf 9597689991)) (node (lf 1053944578863022218) (lf 1008892088639291420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309215443) (lf 963883575726948428) (lf 16309215443) (lf 16309215443)) (node (lf 66528440393785) (lf 1099000918718709842) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706443) (lf 10939990092) (lf 945853784188928050) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1008919576429985870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1004410478438940684) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 7231970428395444469768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642887) (lf 138551552802940) (lf 9002920938456868274236) (lf 14429642887)) (node (lf 16980091037) (lf 100067638165550) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 882810541734133802) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 7305757406889440149516) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 98966515712016) (lf 127557308317784) (lf 86441664369572614215221262)) (node (lf 128106595131529) (lf 138550545711180) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522370664) (lf 107758045659199) (lf 202317522370664) (lf 202317522370664)) (node (lf 3522881) (lf 8560117993903508357140) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490125) (lf 891794095985967124) (lf 9518817189505810874372)) (node (lf 6509830161) (lf 117659824472080) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 102259682181178) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 108864469663814) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268778629) (lf 3539325) (lf 7748515309948968140842) (lf 10268778629)) (node (lf 1378164162030911539) (lf 113261778501710) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 48934106488855) (lf 122606687084582) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284712) (lf 7748263089678137262088) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 107212853313564) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 136901614297269) (lf 1134992876326207516) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 1004403881905946644) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 9002920909869565952008) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 13423370316) (lf 7748542345840383574084) (lf 6107144219)) (node (lf 1614019) (lf 136347495432238) (lf 1614019) (lf 1614019)) (node (lf 16712016073) (lf 1099000916571226162) (lf 16712016073) (lf 16712016073)) (node (lf 3195173) (lf 7748542315054057996300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3342681) (lf 1062930883168370708) (lf 1089541)) (node (lf 56628540203047) (lf 123151745286160) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 136352864600128) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028021) (lf 1044946171204460618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624270987) (lf 13087703056) (lf 7231952437086679138354) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 102264782454842) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189122443157590) (lf 1004410478170505224) (lf 189122443157590) (lf 189122443157590)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657363) (lf 10939367470) (lf 1062963873617641528) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 81370236518420) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 6936642381429482881036) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 981897981551394894) (lf 1098986069003272260) (lf 18143888187405)) (node (lf 56630687883271) (lf 100067638345782) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 1062954527768805432) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 9003074034455920082956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 7305793449980110340134) (lf 13221666949)) (node (lf 1908873) (lf 1117015860944044048) (lf 1908873) (lf 1908873)) (node (lf 14027440328) (lf 136352864600140) (lf 14027440328) (lf 14027440328)) (node (lf 16712130791) (lf 134154378182751) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 89620667891740) (lf 891810588660383794) (lf 10537246859)) (node (lf 1098981675520925844) (lf 117661167190102) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16980386011) (lf 1062924286098661384) (lf 16980386011) (lf 16980386011)) (node (lf 16980599029) (lf 8560090965708674318344) (lf 16980599029) (lf 16980599029))) (node (node (lf 6641530511650192507012) (lf 12080930880) (lf 8560172059089269456956) (lf 6641530511650192507012)) (node (lf 68723570860061) (lf 1116978477548535836) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 7231925394598193938444) (lf 3178761) (lf 3178761))) (node (node (lf 12684894365) (lf 100065759117328) (lf 1062963874825601098) (lf 12684894365)) (node (lf 7896134315035445444742) (lf 136351522422848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 891820484734795844) (lf 909419) (lf 909419)) (node (lf 3277113) (lf 936846588960456724) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 1062963872409681958) (lf 11208351879)) (node (lf 15906349227) (lf 100065759117358) (lf 15906349227) (lf 15906349227)) (node (lf 1728709) (lf 1008923970718318668) (lf 1728709) (lf 1728709)) (node (lf 70926621122649) (lf 129749620613208) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 18143082815497) (lf 117658684162134) (lf 8707908135768241799218) (lf 18143082815497)) (node (lf 135801968418983) (lf 1117010365533585494) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 945860934504169484) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 9002857859474782650376) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462613) (lf 102265520652346) (lf 1098992670905106492) (lf 101715094462613)) (node (lf 516155) (lf 12080218158) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 105014769680426) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 846753701665669132) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 1008892084880637968) (lf 1099005866386817128) (lf 1564833)) (node (lf 1044945627757707400) (lf 1117012566435889242) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 1044942872669356095) (lf 1990771) (lf 1990771)) (node (lf 3227973) (lf 7305757411287486660628) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 909808494495481876) (lf 1335429)) (node (lf 15100813465) (lf 138550545711120) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710789) (lf 109963645648954) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250681444) (lf 1044943972181205062) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 900803497552822404) (lf 3441023) (lf 9002893906963499352106) (lf 900803497552822404)) (node (lf 100617462112403) (lf 136351522685048) (lf 100617462112403) (lf 100617462112403)) (node (lf 103366625961301253300994070) (lf 12818571352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315186360) (lf 6272559592575707807752) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 7748524324844804292664) (lf 14161207443)) (node (lf 16711622837) (lf 109963243651100) (lf 16711622837) (lf 16711622837)) (node (lf 13060808272824844976194) (lf 1004410478975811604) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105473) (lf 1098992667415445512) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 136352865214584) (lf 9002920942854914785348) (lf 10537361547)) (node (lf 1613893) (lf 123158724870190) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 882810542673657912) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 945870280353005580) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 12282290311) (lf 117661166649360) (lf 12282290311) (lf 12282290311)) (node (lf 114912858267791) (lf 136347495530560) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549861) (lf 1098989367538212938) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 13086752784) (lf 9002857882564526833714) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 1116994972370796602) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 119857706909742) (lf 8707809059874974351416) (lf 10537312403)) (node (lf 138001394393267) (lf 85767007764508) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 666609716570521612) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799962132) (lf 1008923977362178134) (lf 8560199086184591867974) (lf 10478020867438799962132)) (node (lf 12027736550504384708614) (lf 109963646500922) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 882810542942093372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 7453232284685629177876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 882796792335859750) (lf 1543577607)) (node (lf 32438747488267) (lf 98966516727836) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1008923977697722454) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 122609640079442) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973575) (lf 13087703192) (lf 7748542335944778924082) (lf 1140973575)) (node (lf 65424767508531) (lf 138551888117884) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980336797) (lf 1099000913752653832) (lf 16980336797) (lf 16980336797)) (node (lf 141304224719085) (lf 7305739390291907379208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 13087703116) (lf 7748524327043827548220) (lf 5838921751)) (node (lf 1423205656064114716) (lf 8265069172313467502620) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449))) (node (node (lf 12684861581) (lf 10201169936) (lf 1062960569982320714) (lf 12684861581)) (node (lf 114912455614661) (lf 119860190675034) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449731119) (lf 1004413780731969604) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 9002812830075578630164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 9003074048749571244070) (lf 13356032135)) (node (lf 1941645) (lf 10201169966) (lf 1941645) (lf 1941645)) (node (lf 14161584277) (lf 1135030259721961548) (lf 14161584277) (lf 14161584277)) (node (lf 66528305946681) (lf 1062977068226936936) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 136350381834360) (lf 7453331383668640809016) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 1135026963066355802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922200) (lf 1044940126306500620) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 974959) (lf 7748515291257270468616) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 981891933633462330) (lf 1062952873400926268) (lf 101715094446217)) (node (lf 1564855) (lf 136351522422830) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 846774592856358962) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 7305793435686459179020) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 102258474074128) (lf 9003074072938827055186) (lf 1564827)) (node (lf 50033081294923) (lf 837769590544482358) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 1062957277017636932) (lf 7852679219) (lf 7852679219)) (node (lf 3162439) (lf 846758099712180244) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7453367392674450538516) (lf 90117)) (node (lf 1564815) (lf 138546786975760) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 963870381587300406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1188959098322862084) (lf 3219847) (lf 828755795830571050) (lf 1188959098322862084)) (node (lf 11142328850567594852390) (lf 136349643374638) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443285653) (lf 9298140911126400680014) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 1099008066416705644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 98966516031516) (lf 8707709980683172020280) (lf 3422724115)) (node (lf 171528109367350) (lf 837755296490569756) (lf 171528109367350) (lf 171528109367350)) (node (lf 17248821457) (lf 860278798225293332) (lf 17248821457) (lf 17248821457)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 828746454143238280) (lf 10939367488) (lf 936857587298123844) (lf 828746454143238280)) (node (lf 11806492703664705601568) (lf 927843783054671918) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843598311524) (lf 1004411580500721714) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3342675) (lf 114359142121492) (lf 1597575)) (node (lf 2392068) (lf 1008908577555300368) (lf 2392068) (lf 2392068)) (node (lf 1495237412451287052) (lf 1135009369000869946) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1675407239156768868) (lf 1099000917913403462) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 2885902347) (lf 10939990032) (lf 1062963872678117418) (lf 2885902347)) (node (lf 133603213631667) (lf 100065759297590) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 1004393985495842824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 7305577260705321746440) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 936859785516105784) (lf 1220629)) (node (lf 33539064487979) (lf 1008905283047260188) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 114362028294164) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 1098953083654438920) (lf 1056889) (lf 1056889))) (node (node (lf 14698111115) (lf 119859854393420) (lf 1098992671441977412) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 1117005965339246638) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266859) (lf 1004413779926663224) (lf 8255266859) (lf 8255266859)) (node (lf 3326247) (lf 8560235083095773691916) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 1368201) (lf 123151745384464) (lf 1368201) (lf 1368201)) (node (lf 8191291231262545068174) (lf 1117015860944044096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 13959422040) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 119859854393360) (lf 882803389405626418) (lf 15944059559941)) (node (lf 134702591025301) (lf 117657945423936) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569931) (lf 105012487979016) (lf 14698569931) (lf 14698569931)) (node (lf 70926889558077) (lf 9002776794681489833992) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 99516071190661) (lf 138549404860462) (lf 8707908139066776682552) (lf 99516071190661)) (node (lf 9224227824150620029098) (lf 109961632383004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 860285396503117862) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 7231871351402665394188) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 1135026965952036954) (lf 1044943972181147718) (lf 103914386186389)) (node (lf 127008023060679) (lf 1135009372759359546) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 945860937725395004) (lf 8389501029) (lf 8389501029)) (node (lf 3408183) (lf 7231889370199221420052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 936857585284857894) (lf 4764917767)) (node (lf 12550758539) (lf 85772108136476) (lf 12550758539) (lf 12550758539)) (node (lf 12470512451469747699730) (lf 1117015866312949856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 1098993765584617535) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 10201096256) (lf 114361155387442) (lf 3154239495)) (node (lf 65424633258023) (lf 136349643374668) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499271324) (lf 860285394758287372) (lf 138553499271324) (lf 138553499271324)) (node (lf 139104664527037) (lf 8560117987306438590472) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159251) (lf 136351522422851) (lf 909830484728037436) (lf 12282159251)) (node (lf 16980091067) (lf 8265123215508996046876) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1062972118746890278) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 8707691942095406694412) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 136349643374608) (lf 115462680281170) (lf 221207)) (node (lf 128106595147913) (lf 119858847760460) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657936489) (lf 945863686705791044) (lf 8657936489) (lf 8657936489)) (node (lf 3440961) (lf 936849887495389204) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 8560172037099036901396) (lf 548871)) (node (lf 4362346525) (lf 13423247376) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 1135017069474971702) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 945864786217418822) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778631) (lf 3441021) (lf 7305793452179133595690) (lf 10268778631)) (node (lf 32439284424723) (lf 12080840768) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254355) (lf 9298167937122211463254) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956283577) (lf 7231754255613330292744) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570256915) (lf 107212853215260) (lf 936856486981173304) (lf 5570256915)) (node (lf 171531867521081) (lf 981870486713909276) (lf 171531867521081) (lf 171531867521081)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 7748542312855034740744) (lf 2056415) (lf 2056415))) (node (node (lf 1946378259) (lf 123158389325888) (lf 8707755023276515573828) (lf 1946378259)) (node (lf 581699) (lf 13422297134) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 1062972119552196658) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490079) (lf 891789697939456012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3211609) (lf 8560235087493820203028) (lf 1335443)) (node (lf 19596607492) (lf 5100797968) (lf 19596607492) (lf 19596607492)) (node (lf 43435743043599) (lf 13422395456) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 1004418179181199434) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476770955) (lf 10939121680) (lf 1062942977796276266) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 1008906382290452534) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 1004403881100640264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 666607517547266056) (lf 16980599027) (lf 16980599027))) (node (node (lf 151734014066692) (lf 10939269166) (lf 945870283305795640) (lf 151734014066692)) (node (lf 32439015923739) (lf 819740898383806492) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 945837291984273428) (lf 1892515) (lf 1892515)) (node (lf 1056833) (lf 6124985642184786214924) (lf 1056833) (lf 1056833))) (node (node (lf 15944730714125) (lf 138549404860492) (lf 9002956971651933814852) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 837769598329110582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 105015709204536) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 1098955282677694476) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 936852087726637094) (lf 13221568645)) (node (lf 15637733513) (lf 981902372551442448) (lf 15637733513) (lf 15637733513)) (node (lf 123709085573321) (lf 117661166649420) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986896951) (lf 129756332286060) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887797112474236461066) (lf 138549404860432) (lf 7453376416366379712562) (lf 9887797112474236461066)) (node (lf 9002857885867424759956) (lf 138548666662976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846119067) (lf 1044940126038065160) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619388) (lf 936846588155150344) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537312389) (lf 102266662314042) (lf 936856487249608764) (lf 10537312389)) (node (lf 1548349) (lf 1135017067730141212) (lf 1548349) (lf 1548349)) (node (lf 958565) (lf 882796790993641510) (lf 958565) (lf 958565)) (node (lf 3482023) (lf 9002758782482003574796) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 85772107743248) (lf 9003056051943247773766) (lf 88521223348365)) (node (lf 118211393151111) (lf 117659824472128) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484325) (lf 1098983325056270396) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 7231925398996240449556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 9002920926362240368678) (lf 10134560903)) (node (lf 1548459) (lf 1116978479696379932) (lf 1548459) (lf 1548459)) (node (lf 14430134419) (lf 981897974504865868) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295513) (lf 127556167467096) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706439) (lf 10201169987) (lf 8560235103986494619698) (lf 13892706439)) (node (lf 101717107957927) (lf 1117005967487074382) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 891817738975625228) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 936852085713371144) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 100066497495094) (lf 114361826476092) (lf 14429905047)) (node (lf 1135011022429913244) (lf 102266661453870) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 882798991828877354) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 7453331359479384997900) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 837755296490422288) (lf 129756331606104) (lf 1319067)) (node (lf 128107132035209) (lf 963883582035247182) (lf 128107132035209) (lf 128107132035209)) (node (lf 202318730346604) (lf 107764958036036) (lf 202318730346604) (lf 202318730346604)) (node (lf 3547567) (lf 8707691946493453205524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 8560181044298291658772) (lf 1106053)) (node (lf 6510092321) (lf 119858847760400) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 927843783054721082) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 108858027212870) (lf 16309182643) (lf 16309182643))) (node (node (lf 110511187370117) (lf 3359103) (lf 882798991359115306) (lf 110511187370117)) (node (lf 1378164161762451474) (lf 117659825012822) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 65426915254295) (lf 107764958093380) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302812360888) (lf 630578720528236552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 8707746009480191049784) (lf 10403094675)) (node (lf 12416639129) (lf 819754098697355292) (lf 12416639129) (lf 12416639129)) (node (lf 843843) (lf 860290892853379092) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 945870280084570120) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 117661167280214) (lf 909834882774548548) (lf 3959644179)) (node (lf 1630403) (lf 138546787123246) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 860290895269298232) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227941) (lf 909804096448970764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1098959680724205588) (lf 872488965)) (node (lf 56628003266567) (lf 136347495432208) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 138551887888448) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114405) (lf 1062960569982206015) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476885643) (lf 102265520603152) (lf 9002839868166017318962) (lf 11476885643)) (node (lf 103916265447603) (lf 109963646271546) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549304248956297302) (lf 891817738707189768) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 7231871349203642138632) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516071190675) (lf 13086851118) (lf 1098992670636671032) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 837755297698627612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 122605479329812) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 7231790286609372577804) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537319477261) (lf 1117005970372755534) (lf 8707908145663846449220) (lf 33537319477261)) (node (lf 12027736550504854511682) (lf 1008906384169500726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1062950674377728056) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 6789149498030877360148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3178857) (lf 7453367402570055188518) (lf 882786900221427845)) (node (lf 15637880969) (lf 1135030259721961488) (lf 15637880969) (lf 15637880969)) (node (lf 15034097870) (lf 138551887888460) (lf 15034097870) (lf 15034097870)) (node (lf 16712130775) (lf 134155385569396) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 107212853936156) (lf 8560181060790966075442) (lf 10537246853)) (node (lf 1499191) (lf 119860190445658) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 1098953083654234120) (lf 15101288605) (lf 15101288605)) (node (lf 139105067245757) (lf 8707664918298619166728) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 12080144448) (lf 8707746011679214305340) (lf 1237015)) (node (lf 68723839311901) (lf 1134992876326453276) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 1004411579695415334) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 7305712370893166362636) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 102264782405648) (lf 1098992671844630602) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 138550545711168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909415) (lf 1004411581708681284) (lf 909415) (lf 909415)) (node (lf 3359035) (lf 7748434233061047418900) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 1098992669428711462) (lf 13355835527)) (node (lf 15906201741) (lf 102264782405678) (lf 15906201741) (lf 15906201741)) (node (lf 2007251) (lf 1117010363385823308) (lf 2007251) (lf 2007251)) (node (lf 70926621122617) (lf 134153237332056) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035172900632860393480) (lf 117660831645782) (lf 9003056040948131495986) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 1135024764043100246) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 945832893937762316) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 7305793433487435923464) (lf 1007727) (lf 1007727))) (node (node (lf 101715094462601) (lf 102265520750650) (lf 8560235109484052758588) (lf 101715094462601)) (node (lf 516151) (lf 117659824472110) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1062972119015325738) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 8560136003903971360780) (lf 3195157) (lf 3195157))) (node (node (lf 1826977) (lf 1116978477548142608) (lf 1099008065410072684) (lf 1826977)) (node (lf 1044949476249747592) (lf 1117015864970772576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 1044942878508122180) (lf 7986913395) (lf 7986913395)) (node (lf 3260741) (lf 7453331363877431509012) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 8560199058696801173524) (lf 1597573)) (node (lf 123156108116120) (lf 100059853537296) (lf 123156108116120) (lf 123156108116120)) (node (lf 42336231399437) (lf 1008916280176803898) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 1062958370959122502) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1138699) (lf 3473791) (lf 891806190613872682) (lf 1138699)) (node (lf 133602945179827) (lf 138550545940604) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038389123694614) (lf 860264503768612872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410180968632) (lf 6567707497755597504520) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 1008913529384468508) (lf 891813887195267128) (lf 12013756563)) (node (lf 136901614280857) (lf 98966516105244) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892581) (lf 891817739512496148) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 945830694444744712) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 138551887888451) (lf 945870284111102020) (lf 12550643867)) (node (lf 1459221259950268482) (lf 136352864600110) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315742763) (lf 882806688410271800) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 114358605250572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 7231889380094826070054) (lf 1409392645)) (node (lf 15503646887) (lf 119860189937680) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967695) (lf 138546787221568) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664461493) (lf 1099000918181838922) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 13423370256) (lf 7305793456577180106802) (lf 1155085)) (node (lf 134702859460787) (lf 1135009370880311354) (lf 134702859460787) (lf 134702859460787)) (node (lf 12765696389844703002698) (lf 114362028195848) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9298289549712696230074) (lf 7231889363602151653384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925139) (lf 119859854393390) (lf 9002956965054864048184) (lf 12147925139)) (node (lf 138001394393243) (lf 927827290380304412) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315726437) (lf 1062972117538930708) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799962124) (lf 1117010368419266646) (lf 8707773038774536716358) (lf 10478020867438799962124)) (node (lf 98531217821735768159698950) (lf 102266661601338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 882808887433527356) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 936839991890591764) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 8560172046994641551398) (lf 2617319431)) (node (lf 58827831894059) (lf 819740904289386524) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 1117010368754810966) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1044950575089516626) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 100066498117686) (lf 909824987169898546) (lf 3154255887)) (node (lf 31339772698647) (lf 113259898847308) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072801) (lf 860268902083624972) (lf 2072801) (lf 2072801)) (node (lf 17249050869) (lf 7453313342881852227592) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893331) (lf 117659825102934) (lf 891816086218522684) (lf 10268893331)) (node (lf 12685107381) (lf 9150512887853136592924) (lf 12685107381) (lf 12685107381)) (node (lf 1099008067021611204) (lf 122606687289382) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 7453313345080875483148) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 113259898847248) (lf 1098989367538155594) (lf 6936696433977169445004)) (node (lf 128106595147973) (lf 123158725558368) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 114362363183167) (lf 16040943823) (lf 16040943823)) (node (lf 3277117) (lf 6936804515414115024916) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7231925411090868355114) (lf 7305658333200028598407)) (node (lf 15906349197) (lf 113259898847278) (lf 15906349197) (lf 15906349197)) (node (lf 16443400341) (lf 1135043453861691468) (lf 16443400341) (lf 16443400341)) (node (lf 70926621024345) (lf 1062977062656868447) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1224996691971784712) (lf 136352529318008) (lf 936852088934596664) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 1117015863091724384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 1044912086343999500) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 115457138689183988937637950) (lf 882780299661443080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349897) (lf 1008908582051905594) (lf 1098981670956761148) (lf 101715631349897)) (node (lf 70922862567481) (lf 138550545711150) (lf 70922862567481) (lf 70922862567481)) (node (lf 9076870068535266164902) (lf 882810542271004722) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 7453367388276404027404) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 4295344144) (lf 1062977062656868440) (lf 1826971)) (node (lf 50032947060747) (lf 900822192269770806) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986896947) (lf 1062957271447494724) (lf 7986896947) (lf 7986896947)) (node (lf 3211591) (lf 8560136008302017871892) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 936856484565254164) (lf 155653)) (node (lf 8191210140627507527822) (lf 100067638165520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1135007169977516086) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 145136138895364) (lf 3375485) (lf 8560118005998136262698) (lf 145136138895364)) (node (lf 11142328850567594852366) (lf 138548666662958) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154513055892) (lf 8265123247394833252438) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554745) (lf 5460866824533992112136) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 107214464581660) (lf 9002857885863061717048) (lf 5570207763)) (node (lf 1405189058732695606) (lf 85766202310684) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101206689) (lf 747678908379611156) (lf 15101206689) (lf 15101206689)) (node (lf 2105535) (lf 8707754990291166740488) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635278472) (lf 5100822592) (lf 7748524331441874059332) (lf 828750302635278472)) (node (lf 11806492703664705568800) (lf 1008908577555300398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915977) (lf 1004418177570586674) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1044949472692207636) (lf 1204363)) (node (lf 2392164) (lf 1116994970222805008) (lf 2392164) (lf 2392164)) (node (lf 1495254455082844172) (lf 8265069188806141919290) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16712114419) (lf 114362766057546) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 13087473680) (lf 1098992669697146922) (lf 5033517067)) (node (lf 133602945163411) (lf 927841588997636150) (lf 133602945163411) (lf 133602945163411)) (node (lf 999917328870719638) (lf 860280996443275272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 7453151213295266594824) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891726479364) (lf 12080930862) (lf 909828285704781880) (lf 1243008891726479364)) (node (lf 67624059232307) (lf 1116991674104348700) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 114359142178836) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 8707908112678497615880) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 123156241842252) (lf 945863679793578052) (lf 14698373275)) (node (lf 15369576645) (lf 1135020364117164078) (lf 15369576645) (lf 15369576645)) (node (lf 7181262891) (lf 114362028589112) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 8707809035685718540300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 565253) (lf 3514795) (lf 828753596807315494) (lf 565253)) (node (lf 1908903) (lf 963883575726948368) (lf 1908903) (lf 1908903)) (node (lf 8781650092566125297806) (lf 1135030259721961536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147507) (lf 14966980696) (lf 8121147507) (lf 8121147507))) (node (node (lf 42333143965709) (lf 123156241842192) (lf 8560172053591711318066) (lf 42333143965709)) (node (lf 134702859460757) (lf 119856968712256) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 74773166751752) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366077) (lf 7231925392399170682888) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 138551552344110) (lf 9003074058645175894072) (lf 10268876933)) (node (lf 9224227824150620029082) (lf 981894680399265820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1004400584578973734) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 1117015865977405536) (lf 1062958370959065158) (lf 10537361557)) (node (lf 118210990497927) (lf 13423247424) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389501005) (lf 945859282216828988) (lf 8389501005) (lf 8389501005)) (node (lf 3424567) (lf 936842190913880084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 891803991590617126) (lf 4765048839)) (node (lf 15772115115) (lf 927827295346475036) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668770955282) (lf 1135030264822464608) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393833) (lf 1098993770618060882) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723143) (lf 13087473728) (lf 1044949474705473586) (lf 5301723143)) (node (lf 65424633159703) (lf 138548666662988) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 882810539720867852) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 8707691939896383438856) (lf 16980549821) (lf 16980549821))) (node (node (lf 14429642899) (lf 138550546030716) (lf 8560199080687033729084) (lf 14429642899)) (node (lf 12685058205) (lf 9298167905236374257692) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 1098969576328912934) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 9002839847275296391180) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 138548666662928) (lf 1044950576230367314) (lf 221199)) (node (lf 128107132035269) (lf 123157382692940) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657395038999380072) (lf 945863680263340100) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3473729) (lf 7748461254658811691028) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8707745989688981749780) (lf 155659)) (node (lf 6509830173) (lf 12080218128) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 1008906378532192310) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 945864779774967878) (lf 16577880243) (lf 16577880243))) (node (node (lf 110511187370119) (lf 3473789) (lf 7453367404769078444074) (lf 110511187370119)) (node (lf 63225878437907) (lf 13423247512) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106587159) (lf 9298167939321234718810) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641238713) (lf 7453115184498247565320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 109964250284060) (lf 7748515317645549535288) (lf 5570453523)) (node (lf 12416639157) (lf 1008892084880785436) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 8560199052099731406856) (lf 2056383) (lf 2056383))) (node (node (lf 1946378251) (lf 138549404860480) (lf 9002902928456405270596) (lf 1946378251)) (node (lf 614467) (lf 5100797998) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 1098976173398417458) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3277145) (lf 9002956945263654748180) (lf 1597587)) (node (lf 1368103) (lf 117653516058640) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 119860189937728) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662517) (lf 111063492919370) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624254603) (lf 13086605328) (lf 1098971775352111146) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1116992773347541046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 882810539452432392) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891726479364) (lf 13086752814) (lf 114361558040632) (lf 1243008891726479364)) (node (lf 67623924949035) (lf 900819991501651996) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 6567707499954620760076) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537051025429) (lf 138551552344140) (lf 1044942872669519940) (lf 33537051025429)) (node (lf 1630279) (lf 100067638247478) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 122607895248952) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 8707908114877520871436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 846767995316830246) (lf 10000375941)) (node (lf 1515657) (lf 1008923970718318608) (lf 1515657) (lf 1515657)) (node (lf 123159329751240) (lf 119860189937740) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986667575) (lf 129756331606111) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474035109892) (lf 138546787147792) (lf 936857586090164274) (lf 9887797112474035109892)) (node (lf 1098979476296319124) (lf 13423018060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553852) (lf 7748434226463977652232) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12147990677) (lf 102266661527610) (lf 7748515319844572790844) (lf 12147990677)) (node (lf 35738222026781) (lf 927827290380402716) (lf 35738222026781) (lf 35738222026781)) (node (lf 827461) (lf 882810541465698342) (lf 827461) (lf 827461)) (node (lf 3383707) (lf 765688908372852748) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638229) (lf 10200924176) (lf 114362766000202) (lf 103914654638229)) (node (lf 127007486173319) (lf 119858847760448) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554371817700) (lf 1098981670956818492) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178809) (lf 7305712375291212873748) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 945870282097836070) (lf 11208302727)) (node (lf 1400973) (lf 1134992878205894684) (lf 1400973) (lf 1400973)) (node (lf 14698569875) (lf 1008919572671742028) (lf 14698569875) (lf 14698569875)) (node (lf 66528440295481) (lf 127550328922200) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113259295359110) (lf 13087473740) (lf 9002956961756329164850) (lf 113259295359110)) (node (lf 135802102669491) (lf 1135020365996589134) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 7748479262460251439112) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 107214598144054) (lf 1044949475376562236) (lf 7896026202252887867526)) (node (lf 1564735) (lf 12080119854) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 1004410480452206634) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 936852085981806604) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 85766202163216) (lf 134154378182744) (lf 1319063)) (node (lf 1044949476249747652) (lf 1135020367875637326) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202318730346600) (lf 107758515585092) (lf 202318730346600) (lf 202318730346600)) (node (lf 3178821) (lf 9002839851673342902292) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 8707754996888236507156) (lf 1138821)) (node (lf 10805813401) (lf 123157382692880) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 1116994970222854202) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 122608834773062) (lf 2007157) (lf 2007157))) (node (node (lf 13490004101) (lf 3383707) (lf 8560172049193664806954) (lf 13490004101)) (node (lf 1378164162030886930) (lf 119858848268378) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 47834326425623) (lf 122609640030271) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 8707493781512778776584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 136901614297241) (lf 837768497206870044) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 882810540257738772) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 114358336815112) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 117661167542358) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 1663171) (lf 13422395438) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 846777891391242296) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 8560199054298754662412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 1324114368627269638) (lf 138546787123216) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912858300559) (lf 113254932774976) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641205941) (lf 1062960575552520266) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 10939269136) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 101716973740181) (lf 102264782553146) (lf 101716973740181) (lf 101716973740181)) (node (lf 189124053770326) (lf 1004411577682149384) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846250203) (lf 747672310840082440) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876947) (lf 113262784528430) (lf 945857082723811384) (lf 10268876947)) (node (lf 103916399648939) (lf 9150422815860589019164) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1044940126843371540) (lf 1990819) (lf 1990819)) (node (lf 141304157634784) (lf 7453151215494289850380) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 9003056050843736145988) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 1135007173736103990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 1098983324787834936) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 6936723450620822208532) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3211625) (lf 936856485773213734) (lf 1105927)) (node (lf 127555698213000) (lf 1135043453861691408) (lf 127555698213000) (lf 127555698213000)) (node (lf 123159329751240) (lf 963883583377424462) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130743) (lf 115461539430482) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771370446980) (lf 10939990062) (lf 9002902918560800620594) (lf 85771370446980)) (node (lf 31339772796967) (lf 123158725328992) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072795) (lf 1098983321566609416) (lf 2072795) (lf 2072795)) (node (lf 16980599021) (lf 9002812823478508863496) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691175955) (lf 12080930892) (lf 9002893916859104002108) (lf 3691175955)) (node (lf 1423172670715281436) (lf 7896134290838605381660) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16443613413) (lf 1004413778718703654) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 9002812825677532119052) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 10201071632) (lf 8560235117180634153034) (lf 10537312397)) (node (lf 8486466154191170060422) (lf 13423247436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909391) (lf 909834889686761540) (lf 909391) (lf 909391)) (node (lf 3391803) (lf 801722103438393364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 1044926379995103270) (lf 11208417415)) (node (lf 1548429) (lf 10201071662) (lf 1548429) (lf 1548429)) (node (lf 1728661) (lf 1008926169741606988) (lf 1728661) (lf 1728661)) (node (lf 66528306077785) (lf 134148203995224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 119859854901338) (lf 9003074055346641010738) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 1008926173499752538) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 76971720040460) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 7453367386077380771848) (lf 1007711) (lf 1007711))) (node (node (lf 88520954912905) (lf 107214866579514) (lf 9002956967253887303740) (lf 88520954912905)) (node (lf 516143) (lf 119858847760430) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1098971775352168490) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 8707709956493916209164) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 1134992876326060048) (lf 1044950569250914386) (lf 1269911)) (node (lf 1044949476249731208) (lf 1135030263480287328) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8255348851) (lf 1044942872669577284) (lf 8255348851) (lf 8255348851)) (node (lf 3293509) (lf 936852086518677524) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 8707773011286746021908) (lf 1138823)) (node (lf 1368227) (lf 109963377033232) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 1117002671233892410) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407239156768882) (lf 1062972120894373958) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1812045835) (lf 3506559) (lf 909820589123387434) (lf 1812045835)) (node (lf 102816485367955) (lf 837769596450062390) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 860268901815189512) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8560181064089500958776) (lf 14161240211)) (node (lf 16711622809) (lf 927840489754443804) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 8707809033486695284744) (lf 1056893) (lf 1056893))) (node (node (lf 12550627475) (lf 138551888470140) (lf 114362363347012) (lf 12550627475)) (node (lf 1459208065340948484) (lf 138551887888430) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449960523) (lf 1004410481391730744) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 1044949472155336716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106501) (lf 3408225) (lf 7231925408891845099558) (lf 106501)) (node (lf 15503515783) (lf 123158724870160) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717255) (lf 1117005965339246656) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 115462680338514) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944059559947) (lf 13086851088) (lf 7453367409167124955186) (lf 15944059559947)) (node (lf 134702322573461) (lf 13423018048) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765570287405265141786) (lf 945860934235734024) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2072701) (lf 7748398197666958622728) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657349) (lf 123156241842222) (lf 1044936275599753272) (lf 86321931657349)) (node (lf 102816351084699) (lf 1008892084880932892) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 1098983322371915796) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 10478020865789331144716) (lf 1135024766928781398) (lf 114362497564742) (lf 10478020865789331144716)) (node (lf 118211393167559) (lf 963872586918969402) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 1004410481660166204) (lf 8389501035) (lf 8389501035)) (node (lf 3277107) (lf 8560036929110215540756) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 1342104577880973322) (lf 837755302798901276) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 63227757748243) (lf 1135024767264325718) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 1044950569250971730) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 107214598766646) (lf 8560199075189475590194) (lf 5301739535)) (node (lf 65424767508519) (lf 117657945423948) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843357) (lf 666609717040283660) (lf 1843357) (lf 1843357)) (node (lf 141304224719037) (lf 936849886690082824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893319) (lf 117660831875158) (lf 9002902924058358759484) (lf 10268893319)) (node (lf 103916399665309) (lf 9298086840443081441308) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 1044926379995160614) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 936849886958518284) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 117657945423888) (lf 8707908148962381332554) (lf 270363)) (node (lf 110514274869385) (lf 138551888347260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 114362363404356) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3449251) (lf 9002812842170206535722) (lf 1122313)) (node (lf 129754989936780) (lf 117657945423918) (lf 129754989936780) (lf 129754989936780)) (node (lf 2007237) (lf 8043744299713359953998) (lf 2007237) (lf 2007237)) (node (lf 66527500640313) (lf 1099005865245966440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971768328) (lf 138551552573564) (lf 7748479288848530505784) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 1135030261601239136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 1062954524816015372) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 8560172030501967134728) (lf 2105595) (lf 2105595))) (node (node (lf 6789122479188201341064) (lf 1008913531397734458) (lf 8707908141265799938108) (lf 6789122479188201341064)) (node (lf 11806208975238779568160) (lf 109963377033262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 882803389875388466) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 936856484028383244) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 13422149648) (lf 1099005860212703320) (lf 1237135)) (node (lf 50033081278475) (lf 9150422830154240180278) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332435) (lf 1062972120760156228) (lf 8255332435) (lf 8255332435)) (node (lf 3260743) (lf 8707709960891962720276) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 7748515297854340235284) (lf 90119)) (node (lf 1318945) (lf 102266661453840) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 109963377213494) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 145136608681990) (lf 3391869) (lf 8707691958588081111082) (lf 145136608681990)) (node (lf 11142328850567594819598) (lf 100067638968374) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 6567671468958578475016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422740499) (lf 89620667170844) (lf 7305793459875714990136) (lf 3422740499)) (node (lf 1405189058732695606) (lf 109961632137244) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1153045214564843680) (lf 1004396185324437524) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056439) (lf 9002902895471056437256) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635262088) (lf 13086851136) (lf 891820484265033796) (lf 828750302635262088)) (node (lf 1597507) (lf 1116994970222805038) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 105015306551346) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 9002893890470824935436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1062963871201722388) (lf 1335435)) (node (lf 19596607492) (lf 1135009369000722448) (lf 19596607492) (lf 19596607492)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 122609506795594) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9597722763) (lf 89620666875920) (lf 945849386142416938) (lf 9597722763)) (node (lf 133603213598867) (lf 963870386016665654) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951382) (lf 860285394489851912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 936830095480487944) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243008891726479364) (lf 13087703086) (lf 8560199078488010473528) (lf 1243008891726479364)) (node (lf 33539064422427) (lf 1135006072613863452) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 122609506353172) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 9003056017858387312648) (lf 8658034753) (lf 8658034753))) (node (node (lf 8043618171440365453450) (lf 123158389325900) (lf 8560235113882099269700) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 1117015860944044078) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 945860937456959544) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 1044912086343942156) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 7231970444888118886438) (lf 9463472261)) (node (lf 12416508041) (lf 1008919572671741968) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125265038) (lf 1135043453861691456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 127557309030504) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 123158389325840) (lf 8707746006181656166450) (lf 9887580933094851559428)) (node (lf 846777897163571348) (lf 123155503644736) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16846119115) (lf 122604674023432) (lf 16846119115) (lf 16846119115)) (node (lf 14020102025499227619436) (lf 7305712368694143107080) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12147957909) (lf 100067639058486) (lf 7305793462074738245692) (lf 12147957909)) (node (lf 9224227824150619963546) (lf 1008916278163537948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 1004403883113906214) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 936839991353720844) (lf 3326211) (lf 3326211))) (node (node (lf 10537361549) (lf 1135030264486920288) (lf 1098987168514900038) (lf 10537361549)) (node (lf 127007083520135) (lf 12080218176) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788191944845590604) (lf 105015977639996) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473719) (lf 8560054943508725055508) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79187223900077411688054791) (lf 3441009) (lf 8707755006783841157158) (lf 79187223900077411688054791)) (node (lf 15771984011) (lf 981870490875019292) (lf 15771984011) (lf 15771984011)) (node (lf 14698602707) (lf 1135043458961997944) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393817) (lf 1098993765584724050) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5301985295) (lf 13423108248) (lf 1098992670234017842) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 963883580156198990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 882782499154460684) (lf 794719) (lf 794719)) (node (lf 16980484285) (lf 9002839845076273135624) (lf 16980484285) (lf 16980484285))) (node (node (lf 12282159239) (lf 138550545711171) (lf 8707773033276978577468) (lf 12282159239)) (node (lf 16980091061) (lf 9298275991627431346204) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 7231970430594467725324) (lf 3408145) (lf 3408145))) (node (node (lf 778255) (lf 85764994203664) (lf 1062964974739882066) (lf 778255)) (node (lf 114912455598217) (lf 136351522422860) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657395038999380072) (lf 1004418178778546244) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3506497) (lf 828743701202665492) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 9002893894868871446548) (lf 548883)) (node (lf 4362346513) (lf 113261777895440) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 109963645550650) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 1004418178912763974) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004103) (lf 3506557) (lf 936856486041649194) (lf 13490004103)) (node (lf 1378133375436873746) (lf 12080840780) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 65426915254343) (lf 9298276025712291807322) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956185273) (lf 936825697433911304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 82814444134824463330082835) (lf 89620667269148) (lf 882806687940509752) (lf 82814444134824463330082835)) (node (lf 101717107974297) (lf 1116978477548290076) (lf 101717107974297) (lf 101717107974297)) (node (lf 876647) (lf 828743701672427540) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8707773004689676255240) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 138551552344128) (lf 936859786321412164) (lf 3959660571)) (node (lf 680003) (lf 123151745286190) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 1098983324385181746) (lf 15638241481) (lf 15638241481)) (node (lf 3178789) (lf 936859782563315724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 1044916484390453268) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 119852807749648) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 123158724870208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582645) (lf 111057050468426) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476787339) (lf 12080930832) (lf 6936804531906789441586) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1135007171857055798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297302) (lf 882780300131205128) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 8707529810309797806088) (lf 16980598971) (lf 16980598971))) (node (node (lf 151734483853316) (lf 13423370286) (lf 1044949475108126776) (lf 151734483853316)) (node (lf 67623924949019) (lf 9297978754052024352796) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925315) (lf 105013293285396) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 6789068428839538032652) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537051025421) (lf 963883583041880142) (lf 1062957271447437380) (lf 33537051025421)) (node (lf 47834057990151) (lf 109963378065462) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1044940129259290680) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 9003056020057410568204) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 9002857875967457067046) (lf 13221601413)) (node (lf 1908921) (lf 1008926169741606928) (lf 1908921) (lf 1908921)) (node (lf 123159329751240) (lf 123158724870220) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130803) (lf 129757339058284) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474236461060) (lf 138551552344080) (lf 7748524321546269409330) (lf 9887797112474236461060)) (node (lf 1098981675319574676) (lf 113263120678990) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843419) (lf 1062954524547579912) (lf 1843419) (lf 1843419)) (node (lf 139105067245805) (lf 801715506368626696) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12147925125) (lf 107214867431482) (lf 882808886963765308) (lf 12147925125)) (node (lf 68723839311931) (lf 1008892084881031196) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733)) (node (lf 3408135) (lf 6789203536828359393292) (lf 3408135) (lf 3408135))) (node (node (lf 10805813389) (lf 12080840720) (lf 1044949476316086346) (lf 10805813389)) (node (lf 8486466157489772093634) (lf 123157382692928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 891820491177246788) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 7453286327881157722132) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 114360350081062) (lf 13355786375)) (node (lf 1941675) (lf 12080840750) (lf 1941675) (lf 1941675)) (node (lf 8929206034056095482002) (lf 981902372551442508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440164409) (lf 129755190755416) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9346855575561) (lf 113262785134670) (lf 1098976173398622258) (lf 9346855575561)) (node (lf 100617327796375) (lf 981902376712224854) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 909832137485139980) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 846751502642413576) (lf 1056863) (lf 1056863))) (node (node (lf 84122774184073) (lf 1116992774085738550) (lf 1062963873886076988) (lf 84122774184073)) (node (lf 532543) (lf 13423247406) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1004411579963850794) (lf 15638257831) (lf 15638257831)) (node (lf 3391763) (lf 7748479264659274694668) (lf 3391763) (lf 3391763))) (node (node (lf 1319055) (lf 109961631989776) (lf 1062977069367787624) (lf 1319055)) (node (lf 936859236700815496) (lf 1135024765922148438) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202318730330216) (lf 122608700555332) (lf 202318730330216) (lf 202318730330216)) (node (lf 3195205) (lf 7231970434992514236436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 9002902902068126203924) (lf 1204357)) (node (lf 15100813469) (lf 136351522422800) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 1135009369000771642) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 1044943978019749958) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13490135177) (lf 3408255) (lf 8707746001783609655338) (lf 13490135177)) (node (lf 102816619602099) (lf 123157383151712) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151174) (lf 14965997631) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 9002641686692668473352) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 981891931620196380) (lf 936857586492817464) (lf 12013723795)) (node (lf 12416622745) (lf 98966516006940) (lf 12416622745) (lf 12416622745)) (node (lf 942147) (lf 882786897200971796) (lf 942147) (lf 942147)) (node (lf 9445859000902036996286) (lf 1062963870396416008) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 123158725681248) (lf 8707773037675025088580) (lf 10537361555)) (node (lf 1728707) (lf 117661166649390) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 882806686598291512) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 9002920912068589207564) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73733) (lf 3490139) (lf 9003056024455457079316) (lf 73733)) (node (lf 1324114369164140550) (lf 13422395408) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 131405666967751) (lf 123151745384512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114357) (lf 1062960569982378058) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 4496818192) (lf 936852088531943474) (lf 13624500363)) (node (lf 134702591025331) (lf 927843788020891706) (lf 134702591025331) (lf 134702591025331)) (node (lf 189124053827673) (lf 909801897895477256) (lf 189124053827673) (lf 189124053827673)) (node (lf 16846250171) (lf 8560036922513145774088) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626131) (lf 117660831105070) (lf 8560235107285029503032) (lf 99516339626131)) (node (lf 103916399648923) (lf 109961632284700) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 936830095748923404) (lf 3162371) (lf 3162371))) (node (node (lf 10477894764999764770828) (lf 981902379597906006) (lf 9003074065242245660740) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 102266661503034) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 1099000916973879352) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 7231871355800711905300) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 1400875) (lf 85772107890716) (lf 1400875) (lf 1400875)) (node (lf 15034097864) (lf 981897981886939214) (lf 15034097864) (lf 15034097864)) (node (lf 16577880279) (lf 115455096979538) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 13087473710) (lf 936859785113452594) (lf 1171471)) (node (lf 31339772796951) (lf 136352864862328) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794205) (lf 1098953083654496264) (lf 1794205) (lf 1794205)) (node (lf 16980598973) (lf 7231952413996934955016) (lf 16980598973) (lf 16980598973))) (node (node (lf 5838659591) (lf 12080218179) (lf 7453376421863937851452) (lf 5838659591)) (node (lf 1423205656265465914) (lf 8043708243428550230044) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906676933) (lf 945860936248999974) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 6936804511016068513804) (lf 3260681) (lf 3260681))) (node (node (lf 12684861589) (lf 13423018000) (lf 8707809069770579001418) (lf 12684861589)) (node (lf 8486466157489704943750) (lf 117661167419478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909359) (lf 909834883244310596) (lf 909359) (lf 909359)) (node (lf 3506491) (lf 8560090972305744085012) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 1098969576328855590) (lf 13355901063)) (node (lf 1941693) (lf 13423018030) (lf 1941693) (lf 1941693)) (node (lf 16443400389) (lf 1117015860944044108) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 134155384815704) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 123158389784672) (lf 7231970454783723536440) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 1117012564556841050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 105012756414476) (lf 1843297) (lf 1843297)) (node (lf 1007679) (lf 936856483759947784) (lf 1007679) (lf 1007679))) (node (node (lf 101715631349909) (lf 963877535123947578) (lf 1044938474623008828) (lf 101715631349909)) (node (lf 1564859) (lf 123157382692910) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 9002857861673805905932) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 12079972368) (lf 9003056058540317540434) (lf 1269903)) (node (lf 1663051) (lf 1135043457619820664) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1062957271447273535) (lf 7852679251) (lf 7852679251)) (node (lf 3342661) (lf 7748479269057321205780) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 9002920916466635718676) (lf 1204359)) (node (lf 1400995) (lf 1135007169977434128) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1135017069743407162) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675405039932162148) (lf 1098987173548294214) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885787659) (lf 3539327) (lf 945870282366271530) (lf 2885787659)) (node (lf 133603213615283) (lf 100065759199286) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 6936642379230459625480) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 8707755016679445807160) (lf 14161436819)) (node (lf 1116994424628740248) (lf 963869286773473308) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 9002956938666584981512) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 117658683621452) (lf 1044949475913433156) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 123151745384494) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 1004411580903374904) (lf 7449960491) (lf 7449960491)) (node (lf 3227943) (lf 1062963870664851468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 9002812839971183280166) (lf 4630618117)) (node (lf 1035927981061849222) (lf 136352864600080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 1135020364117164096) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 122609641062482) (lf 16443547829) (lf 16443547829))) (node (node (lf 42332338626571) (lf 113262784528400) (lf 936856486578520114) (lf 42332338626571)) (node (lf 103916265447573) (lf 10201169984) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002650) (lf 945830694914506760) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732084797) (lf 8560054936911655288840) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 99516339658901) (lf 123158389325870) (lf 1062950674377670712) (lf 99516339658901)) (node (lf 138001260109995) (lf 1116978477548437532) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1099000914557960212) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675))) (node (node (lf 10478020867438799912972) (lf 1008926176385433690) (lf 945864779305205830) (lf 10478020867438799912972)) (node (lf 127007486189767) (lf 1008908583192756282) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 891816085010505788) (lf 7315742797) (lf 7315742797)) (node (lf 3309875) (lf 8707610881700160389140) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 9002893904764476096550) (lf 2617368583)) (node (lf 1342130966160039946) (lf 85772108038172) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12470512453668972421186) (lf 1008926176720978010) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239499) (lf 107214867202106) (lf 9002920932959310135346) (lf 3154239499)) (node (lf 65424767508503) (lf 119856968712268) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980385949) (lf 1004393985764278284) (lf 16980385949) (lf 16980385949)) (node (lf 17249050861) (lf 7748461248061741924360) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282175639) (lf 119859855130714) (lf 936859785784541244) (lf 12282175639)) (node (lf 139100906021045) (lf 8043744272225569259548) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 828739303156154380) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 119856968712208) (lf 9003056054142271029322) (lf 270351)) (node (lf 128107132035271) (lf 113261777895500) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407344877774) (lf 122609506746436) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375425) (lf 7305739396888977145876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 7231952432688632627242) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 119856968712238) (lf 25841409253391) (lf 25841409253391)) (node (lf 1613973) (lf 9150548944137946316878) (lf 1613973) (lf 1613973)) (node (lf 113643749955258445950943320) (lf 1099005860212703327) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1204243) (lf 89620667023388) (lf 846777890921480248) (lf 1204243)) (node (lf 1515577) (lf 1135043455740772472) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 1062926485121916940) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 8707745983091911983112) (lf 2105591) (lf 2105591))) (node (node (lf 720660063086346376) (lf 1116999922454822970) (lf 9003056046445689634876) (lf 720660063086346376)) (node (lf 11806492703664705601592) (lf 102258876825646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032807) (lf 1004410480989077554) (lf 8121032807) (lf 8121032807)) (node (lf 3473693) (lf 7748515293456293724172) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 5100650512) (lf 1099008059235991640) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 9297996782744185028662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332403) (lf 1098986074036666436) (lf 8255332403) (lf 8255332403)) (node (lf 3293511) (lf 9002857866071852417044) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p33870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe542094415872a1052251c4f30945129627984a4899b13c426652f787264bda97ac31525e949162799244a4e70884939525386f2494a988c04f24394c3e2a886408f0f1e1c0f4530d80860e82985c12d10860e82984c10525cd4c1e29386408f8b21f43e253058336076a981c61f26030e843fa8874a5ff040c97352fd8eee21d297dc21903094be6036807907e14bde03c857907ad1aae11086af0d560ac21d0c38907414bd61bc865502be0be227ec4e70e5a13f2904c1a124114b860b092e0a5e7082c1a692f1831e06e2977c20d108e06e43c1c7eb0f054b7610992dca5db1abc1a1450189ce1402975c37902be0bd2974c83f10f721f443d4f978832107c7cb52e78712010c095884307414b961cb839109094b8e0cc80d103b54b86279865b078612a296fc3f107ea10c41eb52dd89ce1cb427e927f07054b6e1ca85b70a6d0d161bb83448f5f07ac0fa817c8aef166c04f851904be21443ee87ae8ae715dc2b98716a5b308540be52d78d5e0d1296ac56100ba160c042885990b21d6641c8758a44f17b43d8d2270f614b4e06d8286a5a315942fd82e30a3208dc3a48850868f0ddc1a352cf86ee1abc1a352cd813e0972965c48909694b2604f8260a58f0fd41f8843707ad2a6629f83a0900f027c20e8806950f2a64543830115154b1638386fd0d314b0e38e86caa583058425352bf86ee18143048348900f0e342d2880725714af601f839ea57707ac0fa817ea573029413047f590721fd295bc1eb03ea061295ac105256701049239203a47204aa3bbc8390eed08a63ca822890871fdc3bcc7dd0ef11ea629285270d751e7e28e851f0d751df6396834d041606541b8883b107a210c44a8889108a1f4c3be87e724f206e4901828902460bfc165476984221ca427385d706ea036c190883b1082225443587850f62224c3b4886925620a1c07c80fb0bd617b412b856300b6027c019859b0a7609843d687a9107221e43a1884d0f3e004428c823702aa192c0f486fb03121a741a352b18bae0dd406d8284a55f1c841c0407589ce1ca427f407181a201d4038802e873f15141cf52ad8a864aae01b822aa4b3150c92c52a98a8e166c04f926504be4a9e3d2878e8d1f1ab439787168d0f1a1c3478716a54b029412f47b991021ee20c3c54b0a8e46da0c1c18303da061a951c11f08dd0b9e1b982e6a5431d4c3f7527b86de49ea94fc039073d0a960179211054a0be294ed19d083e3e6a94dc0ad08214a663ef9297912a1ec294ac4e709fe06dc949c83d252322243be528f82c20612946c72909ce175421785ed250f489c40946ad8d5a1aac29b51d18b5e177a7cfc0ad08253e3e7c791a1250e463a7c7cf8f083610647cf4f8fa3a2107c7c74f099dee3c5c20c8f08a517079407c528983221302943c41d08323df2942c0ad08294a0e77b8f17083e3a3a940c4e7042649ec27f927f8fce49f64228842a4f7084c1c252798d520654198527789e20ddc35c8716a4eb01441d552738c26047c1565271820604b2937c541045149b62b38065077149ae113925781061dd63c8875391061d4a3a2c5390eea44f42a9910f008a08ac3cb87450fea495a933c04701a9495e3ba913d0aa6495a34dc41b24cd1a5e34d86ff0d2d49a642f8792a4c301340ea80d4a4ab1ce43f647758eea44fc930853904561e5c3a287f524a9499e13c8f5ea4ab1dd489f8557221e0e24930925487370e241cd52598d8a171a3bac5bb24b215f43ba855aa4cb00f411543a387120e8a931c215030149862ab8045221d1fc61cf85c70fe2217e43c885ea4bf1b1431052598ab2443c022853924b2089a92ec7f50e8a496e3cb8226a4b31e5c3a287f50ab2495e88780450712495629c83a08e831d044398620a4a7197c0b582f89007200c44087ec8eeb1dd423f8fe68eeb15648a08041248e1e543a0877508e244d4928c1050255493e2138450a49b200c440878ea49705d40b78204a493041409652478a9608aa922c65f02d6129a921c20d03d213f43c28895107549061c785f7020a119291fc0fb110e22243b3523d845648ee09692398f2a48de4318774a46b07a441a88890f0d1d7640188810eb91a2634186890e2d48ce02783aa8a0f13bc2835231872a16dc05b8412a45f1adc1a1411182260444102522d8602160a905c39107b210c41d5851d082501d60e081cb01a20814088821d01aa00bc0e081cb00e91e8e11082bd2415111627a84448e931d243d1522b8f421ffe41c87fea4531bec2f68893244f225443247f99102200a39cc7390ff148963fc888110a5203e435880e8f4b22043d2522382c20812846c59b0b324232410c741104121562b083b68e7b1cf442a521d8aa648723dec7410f791fee39e87faa443201443c881e900f100c40387aca43f1c742f6479d91061e7290ec39107ca0eaa403c745100d1e6e440879a8f9b1e6c44087cc8f771eec90dc8790f51486607e9217908248564358768a42705940b4802ea423059c0b1802ea41f05740ad802e8e9b036c07d438386de0e0a3a5c5d70e5213a406d821109fe20ec420874d0e9620cc3b48869098203e420e85eaa41b0ad408a82aca417045430482aca253482c894841f2211482e20e841b2225452620f9148a4131c1437e8263068d481e038807580ea08121cec3890739481601b8041007a3a12901c2130701) (ReplayFast.packedGroup 6 0xcc29d7c26100b61d0c3d653ad8d6e09941a3539786ee4e5a9d5c34701ce095c9c953a98aea0f529d3c7dd03221a8c0f4848d097d4e960af818097cf098c5f353a389fe485c9c253a1906a20f29b7c38303764dae3c087e697ef037407c4bf3a6d60e825f8c5c527112f9e150802e97a318343304b79832e06640174b25a42a1dba40ac8351029258e4b184dd1649285e43285ea92c72f445fb8bf3142e2c945bc896317cd2f0607c921510824c524b1d36f12c6136498a8bf10ed22f043a5c1950d521d2a9cfc76310c14e1e134827c97a32fcc50b8b7917a208449b78963262a4cbc3b49386a73b195c38b539b87f24e662ec842ca72f1acc1a293958c1a1c5a9c9c5d905094e462c1873d0f214e3e35b8346a70f0d3c5e04b25a70e2c9426d8bf6a71b1cdc9c5c78f04552c9650b8b2517ce0314104871d0b8a2de49c4c0db0bae4a229a4c35326914e1e50b8b2517ce2fcc0628209262a210490a80f901b62de29c2c0db01f14e0e38f84fea6c30d4c9b053818ed24c529bfc2572561488e2799222a6fb1c849bdc38326f31b3409ec8730fc104c609e8131005d4dde40b884ca6df285c9b7836917a2083c1a5933517ce2fdc2e287e510d21c742f585d716f14dd60a08182a6e7084c997537184260d2c9975329a65217aa9b7ca17164a08241a58bd1266e1f9c3b5878117ce0314945536d83ca4d5a9b5c7990fed4da694b8764a6cf1aa41fc84c0a6cb039c21753638f1e08929b0c20b265d4d7e35c84cca6bb057c17c535b81b64d5a9acc04d01a94d5e1c1933301f14d562eb933726a721bc2f553418b8a1c740c886a307f21b349a084c0a6a31b343c1c78311214d3e0ca84c0a69b07bc0fe817ea697057c17d52d3a5a613fa945d28b03754d263908382a68f175421653458af20f529a1c6a309814d063ee888ea67f151c99ed31324d349a42e3533b8ef220c2376c3bd088e17be38784a88bd317bc37685e8a673083427f533784164cd63958382a6671dac3f353318ee204aa997c72d07064cb693f84fea65721a42f6529383764a4c27f486f8fd221ba994d3250a014c9e27f9325a4fa21b2991c8130ec94c862ec8286a63f03ec3b6c76d0bd91dfe90a877ea63b20843f9531b8d4612fa98cc12d001a033296fc1fd03094b4e36692bd90e620f2957d315242e03ea952c02f026a060294fc06900d6081290cd21926294a560f4884ca51303e42f5876d8eda21ba940c475248949ae1de84a890731a8c41c524381ba03ea54cc71f0a01227e43485ea913b047c30982ae91371b2c2a186cc8ed30ddc3b44071809a01c244cc39525bd0a961bc82a4912f139c92147f187121fc244ac20d2529224e01b926a911300d409548878a96497a441c36f2501220620f92bc90fb00e454c487986ea4b4a435c36f255d0e7e1c4839e90ab0e2494f48458b4a4a9241cc4e9251120de1c588548fd70104923438586de0e12142c3750509101e1c684068e9b083c3a644ff89ce13fa1d9c38b07650ee61c583b885d30dcc174428786ea0a1a201c38d08050a0e1ba828287030dbc1c0437f86de0dfa1bec36f06f9118e1c78462876b0e2c1da43b787160eda1ddc38b0775117e1c7845e88c30e3c23044bd89d212f2260c4e9098110b6276842c897713a425d474f8fd61d3a3f4c7eb0fd11f663f587d88f971fac3e547b78fd61eda3b6c7eb0ed907a642281e88f0321143c04811908a204240bc845102d1f7642288368ed721143b540118fba00423ccc7dd0f311d8e3ee87628eb71f743ad47c18fba1f023a1c8390e8520be41c882e8ec320e43b0486990d621a23d9c86b0f65209643e8824821f222408748739112221a41ac88910692036444880c8fab22243ea4849912a21223a3c8950e8d20ce44a88329027225440947d3912a1f4a431c86310e520b6431882c8fb7218c3ed47d190c61f42402c87910091d7e43c875e9057220c41547cf91061f3a3c4c8810f111cde44087369037220440d46fb91361bea428c89f0df5213e44b86fa909b227437d484b91321bea424c8930df5146642785188f1b213428c478b909614623c4c8490a311e16428851883d31e2c0f4476f8f1207a23a7c78d03d11d1e3c281e8821f1dbc08740678e9e019a008c74700211d0e3a180108e7f1cfc008473b8e76004239bc73700214c5e2a1822a86630dc4198433386e20cca25fc4e9097d125e2758496893713ac24d449989d61262217c4ed085d10061c68400880b0e3420243ff871a0ffa232c38f08c913e627384f889f7139c27d44fd842613f2976c37725d94b0627992c0a5b7087c96d52d786ee4b5a98ac21100e949ee396927aa573169495c529b872a4a6a951c61325454a161ca9284a627151c932527986e249e27cfc3951f3d49b61c5926ca4eb0e4493a5233872248ca917c377245d112627a844887570e441d54417872a105a208c3950821103e1ca840ea41b0884906444389ea110a220c4f50881111e27a844685ef0de417b42fb86f20bea17ec37905f90d261bb834886870ddc1a1434186ee0d0211fc21d047d0aa611082a8855b0884156446f872e11ba1eac39307a912ae27984aa895313cc25444a789e6129a17ac37905e90be61bc82f88563088415842ab84420aaa157c221055d09a610f826887af0e4c1eb43d387260f4a1e7c393079d0f461c983d08827)) (q (ReplayFast.packedGroup 6 0x19d45714d29a8ee017424480851cb61d4c3c8926e9a3734a42448d1aa97300dca4c94ad296a0f94a5c94bd80ba0214a5dc7530f22088aa5cce171a363604a5bc0351a4552d693a81f100fa07fc0bf8acca95b01f40ff870503e20de43898507295a49d41d5817f002608fc2b782410d3252cc72054ad80fa52b2a59cae3095a2b82a57c5250825527603e82e91a0652640ff81f10e2612a4a4e8249030a2b72a4ec2e90e26340ca4c81ff095201f4a548adc99f3040c9c88c9ba5fa2222174cd0319360eac12194ad07ca52a423f82e919f232746658cc3293a11f466a549d8ac214f433a858310a6215c40d88632722329ca3b8cbd091204142fb8462a72314f4a4e4cf999360eac12194ad07ca11fc02e847d19f234d46978d3d0ac214f433a858310a61ce41dc848908e234a267cc05d006a4e4404287530f2233e401a94a5295e51dc6918d8ea72339ac7398561272214f442d8583296309046d75391806a382e3cc926e904f0ee428884628f9720843fe47bf8ac2126e2a0939124dd0ba66819499196611f468194991c22346c01a8e170e2607fc254870506f21a4470f853d0cea2bc45568ac90c9a0564705845928ee126c6c088270f961efc1744e0b9a36387c95a8e0aa95700dc93754a98e2652640ff870503e205fc2418479028e1a44a5494b1199652ac66154b180ba52c473594a7806e529aa58c03700ba02143a9879119f252be02e80850ea21ce42b094a50772122473254a98e0a1c4c34894a91c2152b6a4c824507e552aea278cd4a953385ca278e1ea94f49bc3bac7750109220e3968882a94b14f433a92d4a947332c66181f103fe05fc382871308fa11c466a8691197a19d42448af0a94313b407381e8a93f040c0428757246e04aa4e8c9d106022752670c37706f2348c6c082b101fe48e264dd49906ee0de40098015002e00c4028804b009e0e9c11f85250a4e15742b782b11936338470b8d1b1b02348e2a08103045133866708d351a4632742a0805d044e1e3c39c924f076d33861bb8379056233846658ca70a82088c3ca886308fa3354661949d8bf251e2670c38b06ee0de4158805d03fe07c423e817f19c21c1438986911b12361c6c7867515ad33860818ce124de33e61158ceb8a9639f2670c78f0f2e1cdc3bb80c10259326e1bb826919f233ac64d8ce100ba104c93784270f1e1ce441b4cef89120eca671c6010f11338667c8cdb19d6338c6778c9b19c20e2c081805d014a49bca4dc7430f2d52661bc94978af201e411f4daf9b5e525c73986771cd5525e33e86791cf936be6d58daf0cea36d2a4ac0412471524e2a983e524e9524604c8d4d803a03526a1d36b0371340e6a18d0308fe51246a6548f8f2e1fd4a215445806e1534a22548d81421e5ca45c761019952262189230a90f1504a2354858ac20ecaa41c4c32509520603783d4a8ff175c4254d439a8651f6a12947b8082480aa3cc6750c3d355e3ca88630c35350e08281031aae350ca3bc37706f251d608f8613056151ce2d585cca8e30fa4a37c04b075551b613a82d0a8d7088ca2bd4570191519e001800504c21eec14a47bf8bf2040ca3382930f7e51a63bb812aa8cf0c04a315465a5fa04aaa31c12b25fa187aa30c6090555517e1a68bc2a8bb027c066545b864651662cd92c8a8af1d7c3c95455888a0f5aa29c17f063d51460ed81b5162b2c5c58a834f164d513e33a8962a47304ac91c926ea89b158402e83b8a897010411454498a9a511e022944597e608aaa21c045280d51062b683d4a87f18040868462a87b1c143898698a8771c143898694a873187ca1bc8630f2908a60959237045150d62a585f92867187ca18c877285f1e64115542d8bae17aaa15c3710d4a2122a14cbc5069e2ee2a13c72b26af083c9ab525d8fd221421cdc04524ba0e6a9cac61127291b3635286cca84b01041115423818a08240dd54218ab248ca9ccc0e7273114664108518a83f05840bf541da4fa1f7427f81dd0981506e01b854b28330214a0bc77504555056397862f0d294af638f92bca8271ccc34a5333a6660e12a08c18f281f1a94198540d86c64b3aa05c73308a2141a5fbc21117ed0ba6326815905d150263cc8784a80f15341d0535186a24d42a02d211005e0a6417c540388e61332a00d401228619e490054018cea19f48a253ff82d612aa9fec6a325a54fee56893f9895a2b5a9fbc19703b5046608e811904094fd623684e29f5347647d4841b235d4fce23384a2a7e305340ed53ef83360d740ed537b8e421a8c9bd53ed83360d1a199c33327d71f543f0534f8d524d3a9f4c20f25621cac94b87df07094f9e104871d018a2fc250bc849142d4a2e104876b0f024a2a9f2c0c504124f8e9c193e1a42e03e29efc1590c9a07a43e482e6a7bb04d40a2802e964b2c9407c53db88ce129a9ecc5550c814f5e02d8236a7ab1a8c36653bba77606e29e9c04901314f4617a8659055d4f3e08a82a8a79b1f4c93c53cb82d612a29e4c16109514af628092bd0d954f1e06e80db17454b4e38f92d2a78b20ec27f52a5a54a06140c18145241d4a960458091241e4a929e1c01f02a120663a78818a78301f407d53bfa64603ea9dec78303754eee3c087d6a6a3063c35293510375227e42086f3113d4ee619984c10fba1f5a9dbc73d0f154ed60fe82faa7671ddc3d653b18326) (ReplayFast.packedGroup 6 0xe12aacc729262a555e99285ecaaab1cac1bf532ba6561f92aa9c13d0d95505ea0b8088aaa301141d0554f872e4a8a676cced25ee337aaa6c4f109ea552e2d5840ea6df01bc1e8536d818a082438e835326da4dbaaa4c6b9034a0d1aaa3c35306a22ac2aa1c50907414d1603c9344aa4b0d7c96b544186260bea93cc53f2999334e29e947882af334c95a81569d87019411a415782ae334c2a585f7074e012c0288031002608ac3c787951036218c231861f090e3aac24486751d465104756415799a617dc2a5803100a2012c082822b0f2a218c30f81571d3a19e47554157820a012c02885f70a9600c4115879510c6187c7558675049e3ab2033c789013e1e94964825f071e206c39b846508c6055c0718233076249e43ea806699a7012c01880511d62041466992031e51334e02595251e220144758810519a6335c1d48031003200541c8838f0b56105425c95470f4a206c23284610a2a14342f895370a6e3bc41388ec3013e4b2412f873701c6550c0ab8f2724de1e5c3bb812d036206ac0f487d70bf9551e02595251e2201447588105075200c43b885ab025a06d477886e70b99549602580511d6204141d38031002648e47918f2726620284082838f10361cdcaa182290a1a5492114c105045148e608292388bfb17f430083308d0f173429285a90b4e1a1ca72552588c6121c2449524aa8b151c11355438ade15b475c80651e0d496e3b0925aaa8315b41e9523ba4764c4aa9fd24908ca206c3b8553d88c600241dc553b8cea12baa9cc1b5249154de0da923caa6b171430c55338b6e1052a98d24f080554be050841d019102761c7810b013a1cda201c0a10b32100aa96c56100ba0edaa95d25f036a21d43bb9248aa53158c9eb55278ac2160aa92c3d51e0d5486a9083b2aa4720dca90c7cb08c1100e20e8402aa3f0bac156551d90461de4095551b8b36089c95392c8a407480c9895519883e0e8aa8bc7070dfe18ec37453ff8cbe4ffaa8ac51d0a3610c41e99513803a104aa88c3cf07ae01bc1fa550b807a00dc745546784c606841a042918522143411287bd8f1e1e943dc950a85230a44a3387bd2a1f1e54111550d8a1a08aaa85c291051e14540068260aa131534022822aaa0b51247329504aa0f18bc18f55059a2a50946bd8d1528f7040ca3d55038f721e3aa80c7470fbd53fe105936ea9fb01b41bb8231045e1e1439b8595013609a2a7dc2d5061153e60068294a9ef1fa443f54f58e4e0e125ffc37706f22fe45ff8353165153ce1bb837917562eb41a68b12a9bb0f7c2c94e65851253742a6854b1c3e37fc15e8d15008239949019424a9bb511ca6e54f18f321faaa77c36505a153b6293851f0b2552460239490a9d7221ca1b9316a9d34c742314e6581fe3992a73c4eb08c553962a78592a9c30ddc1bc8609056e0aaaa6ed4dd19ca538468a54e3820a480aa70c2791bf2538413a8db8a9c30104a3b8de306ee0de411587970f2a1ddc431925f1bfe18241588017004a49240d480d4a9bf166c2e383512571497e2fb925ea9bb0ddc1bc87a329724f3c2f882b9288e3394112879510c636e46ff8279110e37e2538c30114e1536e2e29288a9b319dc30f54d7802e007c04c54d5802e009406a54d38bee221a705ce0b0fed534642d94cf8f320892430d42f10c1533633e8582a997151c95547ad8f5a1d84a2e54c9808200dc64e4d03864635a2036cd03048a01b2a63c52d04d13996082837706f251dc15886091cc9329604f80a11ad232946ea4dcf8e721fb41d040c181821cda036c06d1b9e53162a0854d1be5530e29285cca9830b44a5c82c89b9f340c0368dcea97f043439b54b986ee0de4a5ac115056152c6a1687b110f13e7e2d58f9ea953109c22954a3820604aaa4fc041283152762968640a8c317043c453b78b7e1e229b1c05d010938d600f823e9c3f0ddc1bc8dff28c235ea70bc09f0191373e6e79447048632b26e7d49919c2511c6e74d898a4a08fa6c0c0391965338602e8ccf806e5062659c05d0ee932a63c7926e994b0ddc174c5b7016e09a2036c2e9074a340ca4c82e90a72154c2ac855706f2146c11f806d06ee147400e82690a3e007c1588ca500aa32a47358e1106ee09a46b880371ce615841c58cb324de1e3c39c8789106e16942cd8427082638d2659c5f91b0d329666a8ccf1966332c6528ca70b360e2c2b085f90f124d8a654c37704d252646548cd5199e32cc6658ca5194e166c1c585610cea17e49db85829953526438981ff095232a4a5887050e261a4462d848919c2396c6c4803708f2527c69a4d298b361e22670c5610b06216c65ec799295532a670b8d811c3e00dc2fc86750c3e50dc93742e99a0652640ff871319c212a4a4e82e924ea0eac02594a319650ba6a4e8d0305d2025ca5442e99a065274389949903fe34a42548ce105d21c140f88ca90cc632f41f38507295b52cc56e4ca98e261c1465482470d322b8a654c241195132f61748ce11a52527468194a919965264659871303fe12a433a8cd508ee2b742448cbc9953332c38287130d3232a433e8ae2a93b09146814d2999c2340c1218cc299c30ba4681870506f21c4c03e949d295a52d41f294a919c2090434c8dab1a372afc551830115c5338623f807d295a52d41f294a9293200dca5c94771a3634a438287131c2e338430486911c3e))) (q (q (ReplayFast.packedGroup 6 0x356c643806318b63542031cc870452354c2be853f008a018c65495a319be19ec23a8d588cf70e2c2798489132626541d087ed0e72206ca9e83b90f12015402e85f70c02328c6b38d45057a1c2a031c0450a7e321c1148c910716354c27784f309ca13d41d087ed0fee1fcc39c881b0ef2218c4168d551a5a3564244846118aa31641dc956f00c6049c965867b032208343a393c49a5b13cc2788397254611cc6964d5589e613c408281031ab2553c6a24d4180020e82643c229075a15f4643956307d934b66a293911acd321e6a08d5504521c0c388857d08fa1a4469684711c0e321a6a0c2290716354c2be95751a8255dc66f8ca92a9a358c29d859b1bfa11f42388d671ab2041424485f70a3314642314dfdaaea3504aa68d630b3655dc66f809f195200ec6a8841f0fe21af46fe4c5b84521c0c27987110afa11f43488d2d18b611c4703c4891ab135be3f592a7108934b66b386751ab533b63ff879684e700d49b142298a8208a4ad182731c1e11e4a238d8284e715f41148ca919da35bc98180370a82354c1c78e0b2b2e17dca5995af0b2a34b41398e06a96708a42be8ca919da13cc27a92f704f2382cacb85f7071e15f41148ca919da35bc98180370a82354c6b195af0b2a16646968d549c170e3c11495a31c16120c6c14e0b9ade4c0c01b8e0b10f9360e27984f52b3108a66b79303006e15046918d832ad608a4707549f8a825254004949e9adf35bcad34e1d808254da6b7c4f509e64bdcabf94871aa109ce2d285991ade09cc70e4e61808208aa70ac047015603526cfc47d07e1360e27984f51b05354e2b085631c2a15842b18d532b2e39846cf959a9cc3398423f95a29cc311c42b085631aa6565c33a85090a22187c43a87771c1e0414ab44d9f8cea14242888d9e9aa752cc6a98e60a8cb1d4c3b94e618ac615849818509006e08ac3cb87770eb202140048e609aa751942b085631aa539867309569808204aa6a9d57f048e354aa59d59b0a12511aa32d4652b461424a23847f2b3551e604b8184a8cb158c2b08d471c2a19f4388857d0e061a6410084f303e613c427a8123030223eca3281050206383c9518d839b064bdc6a25465840207cc09181810ac2158c70a8d470e2215f438186990cfa13bc2798af109e2142428884f525ce566ca5995692b3e4a6c23e8ced2b2e00eca3294789c1f13cc27a8d5925ee383aad3c2431aa54c0e27984f5196a4bdc6514d9f808a4c0a6a3c4f309ea367c97b8d4699db13cc27a8ceca83300dca0c55798f361d42980c621008a4c02385c04d0e1608040fd8711022a56343d1802f05f602ac0bc834703a60542a0cc05b283149fe27784f324332a5c2568a929cc3120cad14d8b8aae48ca696c4f109ea02b420b4d0b9a5a553c6854d3b84224862694c53b1a51341e1568348997317dc30f4ca99972392493f8d072b5a34ec6c58ca92af239826c5c4f309ea158c2b095a6995313c427a85411952362c2ca840e9d0700940a84d8b871e1e943c492c90c0217dc1908d8b2b1a3a0aad6d5ad2b4556c602d8892995300f465455ad9a0e558cad655afa81249baad6ce492b5a107c23f8ddeab5b166c01e854109de13c4ac887970f261d8442f945d0b8e56ae0d486bd09c535ce1a5827c9a0f32e4aba927f1a0e55d46b995ad2b5600f472485412aea13bc27884f5081e138c2ca847f0d7a1fc46b655ad835200f4ad68797262556b63b0957509e213d4208809b019a56ae23f841f1ad949feaa68cb89c5704540a84dfd89de13c427181a90ec71d8c1d14cb9ab4649fc65c8da308fe37f42cc803d1c9214ec23a8227071a1e3c3cb87f52afa379c701959b0bee1e226d1c4812b4532e601e8dfd0902392423a8da324de1e5c3fa847f1971368e23a8e2b1c9214ec1268e3b0bee39246d18677286508d62b1805b046937f601e8e491c16392423f8dfd2b5314fc1d055a79c3a4bdc6b155a58a22187a93fd5a308ea00f4724854124fe0e843fb87992b2149fe724854124fe11fc6ec8de72b3635fc1c686012b221e3c3c485a504de35b293fc47f1c9255ac240826f0a8200f4ac8878f0f2e1fd41d08dd91c06379cacd8d6d071a17dc2d28788997338ac6ec8cb9071e21f227ec2130e5a0e1493f84fcab47558c69355a188e234b2acfc4f309ea158c2b08d5525ee381a40cc819085954f628a850f2a7956762878582ab3713cc27a85630ac256666a892f71ba5385627984f51ab64bdc70a559789e613d46b392f71c45565608a82ae990f13cc27884f518ff321c63f83f918e5564e99285eaab231504932558f86464ae2ac6c609022a0af4157558b8f3254223b1c7f70ec60332ac4c0470131561e39c881b08c6118428883f907655616022839cab0701942b383b6a5fb17dc97e9248ab030f9c227473f90421cfaabfc4f309ea01bc1ee83d0aafb106c1d1557b87ce51baabcc4f309e213d4208840f004a14b4237557789e213d494d557589e213d4ab9c0b70b6e105aab6c609055d10a62158429252955a627784f12ada0fe4ab4556d89de13d4ab6557187b20eaaab7c0e101ca1cdaab6cae9095a2baaab5c4f309e2553aab4caf5095a2bdaab3c12b25fb4bf4310556585f20bec14d823b0a6d3926724956389de13d4229539381ce4e4aab0c20d2abf555c27f47ef896220ac3f7555d8e561754107955ba656) (ReplayFast.packedGroup 6 0x2b1a555cc91155559d61058a6091cb239447d56738e560e12b38c4a927f559be39585eaa64b4c942f4566d829a0b42994c729265159ae18088daacd321a42f356678c621a4ab32c72b0bce598e4379334aacb0c34afd9564acc30e4c1c883f0acbf586c1058a68acbb047c242565b8d46064425f4c2985620b3a5b3c80d107911b60cf846c966b2d9c1a7835316692d9e5b3834d1851571eae382d0a7930864380870f2791568e10c95a2acb3155438556578836448a894c571225128d64f58a34acab07d40fe80b9241d594e2d78433081d4a4e1089292a3b73eac20e91daa52703149494a2180ca08da4f5c9eb13da0d445105651a1ee440c20c90f8988b1c9c62249eb869e0d4c4f5564fa25e19d4899564da25a592e8f6867723d159262d385ccac8f0d6c1a356458b9614da90bc8730d8d1dfe90b84fe81eb1dfc07a564386022da2b20ca0912c60c04502563f827e4b62aebc1230599571e1ad95d6a10f571c2835081a10241fc20c9086ab9b0194ae649d193a2278ab1eca1906a627a2b1dc3cb00f558e610b8506a7934f2421b8506abf31c3cafc8d44ac6f121423384e2ac6b006401380d4ac670f0403d4d4d80263532b18c365026e076ab03c3732c0d296e52f830114b52a76558830115392396472830111b9311638d8c44ac5f0d6c14b9466ac5b18ac14d82c8ac57098c05c5629808a010480456278e4e0e02599c34f1665309e1a68c26a2c73dc48b1841b229d2cc61a78b30ac4b106c80656238b8a4ff2236c46d099958862e292d2ac3f1824156561d80ba016c832561b8426083452f56199b465012b0bc4e32c2b11c42665613a54e4feab05c51b2c1558462e29350a7f74fec56a42a59b460a92af5d5f12bd5583e2b19064ac0b1824b0249999332265c2568994a58f4b1c2b883f0ac1b153c2b4560b8a3a177ab04cb0106a62deab03c18f27bd580605480a704095496009801501d9225e04b960082b312b40ac889685f30a5ca9281f505f15816af7848482d705acaf782fcac07054c17e48978322225aa88d51107d9569e2b895a6ac03051c18b8182a6cf149c29685de906b13b49b386a9106957fe3eb833088d311a425355fd809a0542afdc21d04420bda427d42b0d4a0d4444286ca906b20d442753bba7960d440c793ba8ad315a42c955f9877a579a6a2c5dd1a89459e14f83449eeb459c7ba9152abef0c643139412abeb44fc887841f1ebd57ce25384a302d20f4aaf8c3970726128aaf7c221072e184c29b55ed8b221a62041c057010557ae90984a8abd311a496055e788d2128aaf2c0ed0409578e10689ec902b4d9c40a939a8f071a8c0c886cb0f0606e2af0c1050cf5577e012801f01d957760b582fcabb703147d055d98e021c3c34852efa5de13faaebc2b10599110e0378442abab0c3416855d383ea0bf2ae8c7530e7513e639484f8ab9f18fc2ad5417806e505a894c3bd0bbd3d6e8948f631eb210647ad55cd8ace0eea92bc0372956017492b55cb82d60beaae4c037007a3a5290bd21701e93b0e2b38ec2ab8f07b425455c583da141aae1d1dd1f5a106c8d955c1841656fe1a9886aab7b47ec7d3841f235956ee41a87e0a4b700f492d8e16819700f492d80caab7306449de93d4837f0cd416641bd837a07740df55b782062222adac04b013156ce0d28348ab5f4d045094855883221523d0c7a10ffe49b2ad6c41d0859569e21b807907a555be00a956eab47112c283559f822a0ab2acdc11102a1566633b91fe819f051c16840cb819e000c06543e387c601bcaa0557da5d214027b5cf6b08323d9a7bac41b1ee955be00e8098aa9b46dc8f0841b1f6154f603783d2aa7317e40818294aa6f040c62d4071843a01c291dc03d2475480e01e9202a7bf13ac9ef42a58a660a923f8c5450fe1536629e94d8aa57010cabe550b8a8654aa691c0411a4552c62eb94b0a6ab1cac9aa535b841e4d6a705c5691c152f061088bc0a96700fcabe54a18a7e4c3293cc56324f151c601d9538a8830dd4a50539b81ce4e6a9b3c19526cd4e161079384a65f08449974da382ce368aa08c15f28814fe6022950aa7970d44a08534984164d229e2c20d2705357e10c928e91030e24440487d871221f2031c0631abd4c0e29f8854873715341cd425f813e166c12f52fd8a920e82965c4c308294a9e32f93caa54715a42b58716a47b154ca3852398aa648ca72cc07707a1382e2d3854f0a6d381e2b883d29bfb01cc1024da384720bea479d395055d23c647888f30a6d359e105820f1395358e33194ac9ab70d345914d55869a2c7a6a2c5db0a6d2f0606d8bc09a5b03742ea842e99bf02d4264841499531cbc3484ca38c6e1a5a64bc5d52ab132560c8820d037532461808afa990f010497e4c5b8bf20a4a24ac47d0929315640d846295a31224a1f4495892a368a37bc2b70559139625f86f70e8d12560318243024607cc100817f04520eb42be83f118aa14fc02183a10fee1d6c3bc87ed00c61c0c27784f30e2213c427a8ad115a62b3c56a8473092a03fc08281031cb236149fc86090d3218dca8f4495875e0e2c27281272ade1cdc106819107fa316c64b8cc71cb2020424a80bd1649316e27284910912325491a84bc98ab368c27984f118aa379c303846f01fe525262cc105289531566d18993808248e2385c6090c8119ee020923c80c7)) (q (ReplayFast.packedGroup 6 0xc9670f810d1bc60de41458bad0e1a1c141a58323069e35a45da826f08f61ba20c9c2d504462da45d6878f0f361ee4502820f01b6175c395977b052600240c98107046e07a43a785650fce214419296ceaef7036c10785110d4e17ec11b86fb10922144030977cad93387c0368c9306da0de468a950502063294bbd8dff2d92366416a942516d22eb44a4878f0e6e1ee4030805f140a0a4c10785d70e561a9c2fd88490df62144bbec7df0f661d3cb67832705095b2670f8d152d921a346918df2ad93387c68a810303fe07c41bc831f2d925314a25577b9c3e34540819505192601b41bb836d0a9617e43f5878f0f2e1e543d287b90eee218c14982e305c204940d481b5036206ac6dc826b04ee0dac6b48df90d7a0cb412f861b050209fc39192949c3f0ddc1bc8d7b1c3e51d49e78de3256a3452bbcc0ff06ee0de4a3a82a90572378c0828d1497fb37fc349867717f95dde2fd92949a07340c6dc577588620f8ab8cc03b036a0332608c351182152e61bb837905520af4a5c8dff0be25c62bb9c37706f20ad415457718bf237fabb7c2d51af55db610789e0aed7591437457698b36171abb3c56305aa160c429879b0f7208dc0048292aecb027c39b576389e613d41ed974eaec33924bafc48928995d762a594312d055d6e2fb8464aeb3155ca39419f833e0482babc21903014af610692bc8bcf1b2437985e6aeab036c59257538ca6128aba8c6330c4a14daba7c56d079d5d3630392c0ae7b068cb9e574b8162104aba4c21502fd4ef69de86caae8f1b64ba25627849a0fd2554cac506022aa209ec6cb027a589a21fc441087e1112ba2c5550b9951eea3d9424ae87069435c8344ae8322443f48382ae7f53dc340572b872a1554b95526b8e021bfc935573d833e00bab9dc31b03055ce63298592887f07dc21f84ccae6f129425181fd0e1e111a9bcd37907015cd60fb84cca6bf06949af46b18d621ad429b531d8a924c72b99c4e909ce317ab98c5c51bf55cbe2b586570a6d5cb6a4297012a755c16b829712ae1b52acb868e56ae5716ac29b572988ce31aab7cc03f2df2200c1d15727807a491ab92c4ed09d202942d28406990313b427484eb09ce32141de8c80ae4702b4b90c04f01a95c7e39c94851c255c762388cf2ae1b5c343c7571b8f2e20bca9d8decae3319e430757178f324c4aa9dc4eb09ce54eab7cc4ed09d25be298ec3a1263a5c4ab8ac0472dd55c4e2fb84e909d6117ab88d6f529e353c4411570d8bee13a4275970cae1f17dc27484eb26261e3cb86c81b08bd5c2e1298d9a873f13a427585f7073e4c7422f570990425bd2b83c4eb09ce12c4b7a9705903620a2b81c4711ccd5c0641687fcadff029c0568444a90b13b42759484adfb150473056fb905a12c2b7cc0a108015bde021839d263a5bd627484eb020a1182b79c2791a015bc602e83b4addf094473f56ed83aa5bae05680d4add309e474056e780b60212051c7a5014609840c9873680ff5b3c03f56e58c020a4ab66c599080932f665e880081cf039cb6647bd85aa1ef411156e386f2195438b5533816e54cab70c0792dc1481e903823eadc315e41e954338cb612a2307c54b2865182e307860b0e2d5b7e32b87170c1e12aab6ec55707555b6e10489d8a643181430187169b5b039c9904dab9b5a36ac10256d98ca2193c29b56458b9259122c5c20f0b154c7e10780dd0e56175498f5333862a4d2a935c3bd24d607f4223458ba66603ea2c2c5850b1536be3948dae8b17162c35656d78e4636bc41f884110f621a433f86f90bd936be1088500811336bc4b1408781120004043435d86ba4fb2b6ac5750e2d5b4e9518592ada3083cb4756cf841e0e0a3d8c5d70bd61ec414356cd8bb24e64b5d8286ad974ccc07c56c984a2093c0be56c78ada164ab62c5d5025d5b0e30482b0ad830f3c1ea807308895afe2d9840ead7b18bc65456bb902e1ed224ac4951c915ae610c93538e66141a097c72b26a60dfa094c12f000a04a2a4dc05b2936088aab0c7292ac117961fc85d50e3a171435185e510da1f7440b84c12d6f079421656af820a040c8604c3f8aae1732609c3932d5d2cee59d8c1306a230fa643c54b190d542e01d950aad3b098cb4e4c458e4a3112b0dc6af2c3511a632b8468abcf195caf353658bb24d92b5ac03925f957a632b95e8ab97197cae553a789d24e9a40cc4ed103151a608294688d0f153c34352c7acc24b1ab59c63d05a159e6b3c84fa9c0f10dc70356b18dce1b8416856af8ae214dab56d1311eba107c88556ab8b5e103a0b5c16b24895aa6059833d0236069ab53c39b229d5a967cd91cd08364672b51c3bd254d5a86112969fa86e188ab4ec1a12c8d564e105886e89f31ca4ac984f8ad370d346105699958e4c9e39493270bd55a5e31e969586ce033a437c86f2ce55a4e14b92ecad23053c02945df8ae210dc2ef568fa66a21be437966ead1b0b4417582cead17150490056898a82151c2a691b2ad0f158c24d56858bf21882b41c5f70c415a060a3817eacef0d34b3b555f8e52557a552c301154910f621e91d0acff483c0c24f4580ba016c7a2506780ba016c833546b813e51aab3ec0411d4159ee16386e50599418e02e805b20c5597e31d855a9923597c64856798e52555a995c72b26564cdab3bc18f29fd586e1af834694b7296c5354c91ac36) (q (ReplayFast.packedGroup 6 0x7e462d8dab29c20ad47398cc3a56a34ba62dc34b2892019c17f847d08fe0b42005c00b05125124033851308fe0b3a289d44908fa019a005c06d03e207e40ff820300160afc6d582d5058a39cc2a5944900ce08943c787b918b6043423c8e54801709d467b8d2f020601041a5944900ce3264036836d06f20d9c1b28d7b0096330c111878f0f4a1e6c13b8e6f04d635c404f92a928b2526c140851300160b549eb4d7b84ee39bc1358d7104ea33dc989878f0f361e941b2836706960a24a248067193201b41b68379013e4aa4a2c82811af639ac2b1800b1c820bfc16a82cd144238442ac95709af75124033855307560f947204d698a9e173268ac2771b8d064e0c9945a9a070134b764ce5883e0e6a656c4f3273932969ca82b099271c74a6d4c058a3e17325ffc5f7020a518a5fec4a107ad0cde19b82b081fb041470e850d2a7d03de07b81df01f92eb60f881ff02fd2eae0fa8344965f1c840c894fe96570374a134a1f87f2287a594c0dd277e34b250fc4ff27421302199c34d266e063c19941598e4a0562502c6b322cd254e9929314929b4a1c9cd49498c621a5a490c6550d3124262eb87292aae36ba361c6c31f4123b64c38983005d233647688e9005d22de08696e490d70434a8196e48f7b1504112474fac165922361d1a3083e47ca360d19f083e47ba2fdcfad0cee3ec228bc5ab08290dee2c3858d0a6d0d563838344864b3d74b2b910a852314ac2918592851f15342a0911084bb47ac8e6841d1f3508ce29885230b9908c629785210b9906ce28d83d4820f149428e8592813b0a6417a407f96f2076a007c0970305002e01e82230f2e1d843c787a504be0cac196827f001e002c14582e305c208bc3a1807f12421714066407f8b3601fc04e820903d21c74426409d909e1c8445b407f8a8e0972005c59b0a8e00f411187970ec20274005933d018a287a005c00b018a286c105886b0e42554a005c03d04461e3c3d2825f04fe166c2a387b90f361e6492d82090e3a01fc11b800b00c25ddc3c2407f8a221594149884d020e07a2007c03d04461e3c3d2825f04fe0cb4195859b0a8e1e5c3b085f9001e1e2411982310ac615943a18107020601fc04ec0cd0b8a2cba03fc07f0d8250ac426877b03d24bcc1048a1a80ff4cac602400f807a088c3c9885f0f1e1e9412f827f065a0cac2cd85470f2e1d843dc800f18b60b8c170807f013a06cc12ed33d018a23320d9c6c1285621343bd81e925e6082445b409d9242031c48486c12856083c3ef886a80ff01fc04e85c5124102760d880c503d222dc395884c80ff5da4a2e86c103624a52033c37906da01b4649807f013a36e4135827504ee0d941b38d6919ca37e465293130f2a218c12e8dff00ce06cc6cc824f1be64e446f541b38b364c4c3c787a504c21e543e887970ec21ee4954827f0502151c01e81b280cf09746ff809d1b7209d467282771bf24c4c3c7854704d635a42cd803d194a01b41bb83791af651d4bbc8de3071e17dca4d80668367166c195832d0bf20b54149800f0012041c96881b3051e082c181428f818e083c595425d813a36e41358d6904ee37e42cd827519ca329403f93130f1e1e9413087950fa21ee403692a904fe0a042a3803d06ce324c1b6837905760b141608d7b1a2a3664195832d02060b5414985170bf61cdc03081b3036219ea0d9c1e90fce21340d99335180906ce390871b0609027603f806d06ee02746b482e904de09b46ea8df919ca166420e85472626329401e933d0f2e1af436287611bfe5c640668d1503520d4416182bd17fe5dbc6cc409d86ee0de404e83231af651d47328de3007a06cc6ff958d1a2a538c11141b3813a0c8c6bd8e65007a0de41bb94751bc601fc92387970eee51c468a82b5022a3664a5c8dea813b01fc1bb8379051e35eca3a8e651bc600f404e82b5044634543cb877728e102761bc8377051e35eca3a8de3071e399401e8ca500da324c1b68d9904461e3c3cb87950f4a1d843ed825d04c20a0413f850f0b460a4411782dd05b61d0c04e80ff056218246ff8325036607a4426837b0d860d5a192c359018e0d54361820f25290a46732803d00fe01b46cc82230f1e1e6c1bb870506f21c4c9eb8cad04a237cc14882bd17f90a4605d834b06ee07c40fc83791a2a076c0da8b28851f01b414783251b320b54112850b05210c961478223006e0c92147c06d0f1e1ee4147874f1b310a3e16a87bd000a0a3a3a7c78f1292142c3a749498f721e9403f92c904c2541400682c32ee20a523a7c06d049a5064656407f80da324c1bb836d06f2387c03f8b6b17562edc4a682d505c60b841178d99049e0934a628cad140e089401b820f01b659cc2eb93e90e561e3c3f387df03d221242d180a284b751640c9c7a50f1e4c4a03fce1f0326339401e807e832709b413a8d0280ff387c1bb807f064635a4174826f04da37546fc8ce50b3210742a39313194a4cf43cb8351291501fe12d837906da01b46498e1f032636646dc826b04ea09dc6b48ce51bf20cb4652931325521e3c3cb82810eb21d3c171822f0e6e254c127824d1be632b42f1925d00fd1d3e13a8ce5194a01b41bc894929360c961268cac84b70de41b6806d1926387c0c98d992d92003c145828d16d20c946dc826b04ea09dc6b48ce51bf2096c2a393130f1e1e242b1824f1be5) (ReplayFast.packedGroup 6 0x40f42bb907b013e158c21384312176019422e84c3259614b423a8fcb007619ac3c784730fd64322335c38b0e721cdc1dd80ff090e11ba22ec0bd083e039c81e90bf083a42f421890bb00ca0e2c213819f0aee41ec04f8563218200f4989878f0e721cdc694845d077515de65985b719be19aa073c0bd083e107485e90bf10a642ec116819f04863b1498987970ffe15841c5853b083e02f420e90bd00660174a96944d084e039c918841120f6130c04f8577218211743a14cf7a54e11ba0cfc41f017a43140cf8245207932ce2d984c70829214e21896e0833f02f420f90bf083a42f40cf843508a1067e05e841f083a42f40cf907b0e7716dca998cdf098e19ae174826b0689067e20f80bd217e067c7e5803b0cd642ec4298427013e107485e8cb300ca159c1c5873b0ff60eda659c4332d5e130cb5780ff084e01942b380671afe115c27b85032186182c23783b7090e3266b7d87fc90a702f420f8451217d19ae05e841f218a42fc0338d7f083a42f42189541003a01dc20884c9040a14143354787816210d4208466b883e02f422790be833f107c05e819f2189146626396be833f02f420f819f04a23b120cfc41f017a11d485f841d217a067c28c90bb086215b41e797392be5067e20f80bd217e107485e95150a3242ea05ec0bd0cd61e1c28c819e8f0f11fc7eb923d1d3519ae0cf80bd08fe14ec23e84711fb23f540938fd2821f043c3c34519807a32cc9894127891215841c586750bee049c00483b90ffa1fec431878b0b7a18620cfc0bd083a067c33583d90a3119ae05e866a833f067c28c80c10cd711fc7e8451988fe3f320cfc47f1f9d0306a8a84310756004c00a94af07a502f620e80bd002a03040cf85190756154c86990e52a2a437228cc51921ca0f6c866451987ca0f64869419f8182067c28c83e707b233dc7634519833e15f406090cd07ba35c4765419f883a02f400a80c1033e00ec1d585590a3219aca8a90e71b0e438a335cdd51b0e434228cc03b1b56436a209c5f70c1d067e0cf83ab08e2433c870951521b1067e23890cf07b24382093c5f70a86122433a8463103621c4a9a40c1824e11c41c580bd002a1fac3c787951036218c2098519020a17dc060819f0762118a28cd0e1243a43aa209c5430716158464c819f8a8617dca309682824f11c423e80bd083a439c86f8d8d21de43b405b81050912004483e8ed5247a55ec87985390ac2049c98985830f1e178c2f0866b0f4a1ce440d9459076620d423041278ac2107442987a50e72097c93680e7076502f6238819f0a4a107468a841321b202f486783d91b8e482a05ec519082611f4876805d28350046082838f007601742448d2f0a220ee440087790eb6004409380bd0101375623e90d49a5f041401d805d0912118c69788229b8f004c6dcc43107a5345620990e08a33067c28e859508fa11c468a8ecb21c64384873923d28de0f741c781050a8617dc8728519219934560cf851d08e211f42ca841d2af63b347648ed51d9e0e3c08281570a8617dc1d5920b07ca3b1c76885198912158428c419f883a067c2098d152af636e42388ecc9b73104c238841d1a2a436420a84cf19ee43ac6bdc3e508ad20de062812888270414901419f8722107429185590aa60ea41d2819f005e015441b90df21ce43cc6bd84150826545487684b9084e435487781050912548a41bc3910752148c0cf802f00aa10746dc8d150fd61e3c39c8471074a154c86c90eb082654542138837219d36e61c883a90a46067c0178055018304141c7803b0fd648ec060878e833f0e942a985590a72146c01d841d08e2067c86d90d921ba36ae86f8d878bee19d4307419f803e03fc0918415082612e40cf842702ca0f546c390ed21de43cc86a8561091254826c3c7eb0f1e1e5440d88632eb643ac64cd0e90cea32626bdd2cb21bd35c667b90e49a5f1de43ad8127018a020268ad0d72596438267bc53b007652ac3cb94170eee1d6406280850012049a64cc5c50c45316e10c815f062651e24b3c6552665240e10480c527110db62eb92272561031e1a693368113063c1a881ba8017259c6e38cf70016512403381ff040607c40fc83790e263904044824f08fe0f946d5818108ae11f4a098a868113259c6e3800b2892019c0ff83770e0a07c41bc8713018e0dac0eb836d08fa0224126945286db11f434840c79cd635ec6b8809f007a34547378c5b1b0e1e5c3b080c70016259c6e38d2f00da1e3c3d2825f04fe32641b683790e260da43728ca90bc62c4c4818b1712c608bc180873701460dfc10781552a01361e68a93131cdd35ee4b3826b1b8d34564b38d1499ef09d467b4d2f86ee166c2cc8d7105d238b262dc1a918b633dc005837712ce371c1b586e51ce61b9c73785430d7a5124033803d04561e5443184712d06395262dc96704ea371a4b3c513198634bc005837706f239cc020854b1af608ac3c787950f32218c6dc8e6f0d8a534c5e18967176a2dec72a94771b0e040c2fc832318b536e66bd82791b7135ee6618d2f1ce6512403386bd1af611c472a4db9998634bc1a5800b06ee07c40fc945119ed330ea24847f00cd316ea7e8d7090ef533c43b400b8016361ca3b8e550a2639cc62d8dc70572330a6bdc5f71af53666a7192469af7152c02094310c41316e0058d8728ee39540ff820303e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe441cb88e526e61f543178485126b22940a388b089cb0e4c1cb8f6909123dba246c4e907260e5c3f387df03d21394246915891cb036c1b7820d032213a4472874710764c52472c39107260e5c24684911f992326396820d119225044d480c527451f261b793a70f91212e0628bc08fab0d4c4e488fd12d218dc0a3831b05a11f263f393488f8b0e4c1ca839722ae12248b047c3890a051c4af42e787260e5c9ff8f9d1da223943e18f9d07260e5c25281fd072a57c43878449136607d438384cd1382190c0a988dd05ce1f2440b89a9273625023e1c31507260e5c9ff8f9d1da212940f688e503ea1f0c3e288d327e223623e2ced107260e5c25281fd072a57c4387844911de07d438384cd11ea190c0a988dd05ce1f2410681912882235a3e1c3150f863b4447b47c3abe2190c1c9839727fe3e7476884a511ca054c46e82e70f8a0dcc0fe83950e1e11240fa8707099a136c3e184dd122e244c49184e90d461c6c2ea884a8f873b443e187c7805a008c014801b11991f0eaf88393072e129432193ff1f3a3b44472815311ba0b9c3e387b30f861f543e488170fba1f141b981fd0e1e07d43838393072a11241cb84cd126a24ec38d93cb128a26c49d58978928b13a4351947e927726d49cd89c2926b251449a893b07f220e246ec393072e3b449ff88dca2cf0e441cb86410909435e1ca839725e63d4c4bb935f136d3d4e10581910371210e35187210d95169605085a504c10c5618a81d71086257c7a9852f0a52051c290853311e1432e01e8412a12321c40028c549ea70c540eb884312be051c15f82b928923e741c9839727fe0e4447290b092bf00b400d81511da22572421c34b0a6600b41ca839710860ae448282af26be257c7a9819109d6048c1c88393072e22c410490d703721dec2728747091a3f36a2491849ea70dd449344e5906613ac244849109c9210ea24839107260e5c860848921750c5618a92e4866b4fac9e543158a6600b429086e509023d4c3208843055a0abc19a8397072a4d7c4af83211f3a257418a848908b651241c88393072a3de48459181200200f409593b325710c564b48397072a4d7c4af86a306420d2c1c89449232242447bf92b911b21e9418a88b90f1e081c989937c9ea70aec421c391072e459c421848928923d447e5803d2d5e49443b8923710361e54a86846290870e441c98395219642ec7e68f53008a1534a95884324a1459e1c88397289243026a1c391072e24444d189ad090a082c0c893490246350a0fdc1fb0e2d439632a82f68f77043419182950f764ae2401c8030805438e0a38484a1c3066c1a050dd8a9a52ca07ac1bd041203d286dc03d01424e3286cc5470b32502411550d7a1ae249a7d4d44920113b1e014801b01a93a6e7638e9a9f273ea47c99193083a3e0286bc0db1161434e1a988b89fa751247e94f9388323e4a7e9c3910726461c7e988b904a2093412191ad221e41642b08541044a1e3c3c8879b0e7a48b44c34f93883e3e4a7e9d4491fa52eae14b82f705ea1c1c5d54fd387223bec1c99187006e52f2510c6e5090921562a28854931f175c499498b8e0e1bf434a49878ace2882496c69312171c1c37448b99172434c4c548b9917224b45e088b91fa6263c2708987018a242a869cfd309b6263a868c0db219f084407c4fd39fa617144c34fd584224f8427f4fd39fa63f544c550cd8bae4c9a7eac92d0bae3f3c45c4fd39fa613744854493909a122c2499235097d3f4e4c3892d27ce22e27e8d215108213fa7e7c211264d3ec62c89660935f0e4c1cb84eb09da23bc76789ae811303140444f9d8ca657c27bdc29705913b461c983971d9f05842524ecd82f21a5a765c213069e4ff218ac31527493b262e29326837f06fc1684ec786a62c5274dd45f162939ce36f86d50e2d39be31a86969cd70d849824e658aea197ca404e55834258aa366c34f0d99390601e80451ef5169e2d385a90e2d38b6b0095e482d70f0c32f816a9c3f1b0433a86c29c231474a4e4dff86ca0b3a6fcc419224537ce39996389bd705946d54de38e1e1c0434c47ff81d21ffa6ead59923f5371e0b284a68d831b047ce4dab8ca6129a6c3c4c309c535c626184849a5f11b42714d158432141a42dc32329f209823ffc40d08891eb637097448e8717e4bb345778cbe577222ec7ad28b1039e35b8348817b02f420f845d1d8a00cc07390bf26261e5c3ac8743218a0f7c2bb4743883e02f422e80e7217e107485e857d07e210c43a182ff04aa4be422692f68e874c4c3cb8759017a107c22e8ec5006642c412096e7207919ae2b194cc8aef4d8c85d445d81ce107c05e90bf07c20fac86190bb218a15843ff853b0b0619f412690b0889b15e41209253047d039e20f80bd217e039c0cfc50508ad039e05e841f083a42f407380b1016a007485f80671afe08140cf90bb0862381c3a183d30942149420784c70e2e140c226419f817a107c2bb8ec52186067c1d6866b0cea432423990c109121172335c0330a764b522bbc19f017a107c861841d217a42fc07380b50162019c6bf82050cd605cc858867d0aee14ec2c187ffae2e216a3a1c4311cb119aeab780e68aef158c2b0903d10a642ea22ec41f017a00cc85d944d10021d6c9b140e7817a107c85f841d217a039c20884cf089d039e20f80bd217e107485e819f01ce) (ReplayFast.packedGroup 6 0x24ca072c39107260e5c0dd80e5035e10741738f7e83770e4c1cb81bb0802106c7d284891f190b9e2448f78835f0e441c98395072e06ba072c41f083203920ddc39107260e5c8d48489231504f61ba893281cb0e4c1ca83971f1212247c840e1827a3b443e38393027a57c43878395072e12940fe844903ea1c1c26688dd06e6054c7688f9d0216039407081ba81cb04f407284db2be20e4c1cb84a50e1e0e540fe844903ea1c1c26688dd06e6190c26e89171226248c45484e907f21c742ea86a301ba213440b934681cb04f40858289072657c43878395072e12940fe844903ea1c1c26688dd06e6190c7688f9d11f623d447787230baa20d446f834506964d0426d88fc81c30e1c1c8839511ee23ec47a88ef135e1c94106819107f24ce4720883b10661d1c25e80e101ca043439f943e83770e4caf8870f072a0e5c25281fd089207d438384cd11ba0dcc3218ed11f3a23dc46988fb11ea23bc4d7872509c20fe447e86a3283a21342ec88d6827b14cc290852f0a5204f40dd82e713760e744cc88f1091e24540eb848d25c90e764de871b06960e441ca839709ba133c48a89a1136e1a8c0c888c104120314adc93bd0b76185433c84851eb60afc4ae42e7827a0e441cb895d0c6e121415f86970b2226520ddc34b07220e5c37284e109b613542428915137226dc091820d03224bbc39688b8827b04f445c419b883645a209ec13d122a066c4dd872705ce26f41a9810b037626dc26788ad137106ee1a9820b0e4e0a240dd95c105fe19e43c1895d02460b1a0ddc19106a6082c3f387e10f0221cc86b81bb27aa0c56081920285cf04f448a84db137210a44d0419b827a245408588b9033626f426d89b913421cb4214419b851225741a98391072e18dc24282c902460bfc86b936b2b8104f627084dd09ae26f44db86a3075e26f44dc871f0a66148429785290279042e29985210a5e14a418a82e702160e7448a84e1137a137426b89b9136e1c7c35183af027b26ec47882150282076c97281f5033618540c0897705fe230445c8211069e04f21d7c5a112b90e760858405073a244427089ac873b042c1d784050f8e10ac48d839d095a2472215c31502160ebc20287c709221af40a0859d25ca10ac4d444919222085426b8141134e268c97281db0e3e1a8c30a819b0d9625d49e68884880b0c5408583af09221014272859d0c3223ec4e48141042a076c0cd850b12fd1866272831502160ebc24884050b4223644b48141042a076c45c819b069e253a2d0c14d0c6e4b922cec4ad11ee271c0a0821503b6066c4be850b869e22e2272c10b075e122e2708405923612b448e839d11a510061c98395072e10021d7c4dd09b6133c48b83af11a510068eb848923750ebe49186a3122213ac1c88395073a2474323871b121a08c42e28f8f089622a448980dd0baa0fe49a38e3326ed0e761c88397120a18dc871410b89160e7426d810b21a626721cec50b0217042c1d7831509ca1f5401f8491073a1fdc3bc848b09b6133c4d689a30e36064420084810809142e24583af021e06d428580c509b6133c4528391072a08c47c79449089622c445f88c3028e0fe4801450b89b6434c4d6448b82160ebc256848b021e031446344918f8a139420d87d4891712b44d344018d464b9420086150d96223c09587dd020a12fa1d7c10b05ce122c4dc8725075e2682247c66303520e441cb87c30a661484246c8970c810ebe4dc820d03520e541cb8429137a138c9af897727760d449e586a5075d10a646084d5136e0644062889502464b9431e895c82170b9c08584290917136c4d089bd126e4f9c46044298852042c26d88b906a626b408780c5119d10a608583150f8a13943ea841b135210a4215c63712b110061c98397080110a626784db080b22e40d48d4288033fc42448ff682170b9c1ca8397091a042c4dc89b7041a4d7c26a8977137a1a949e5871f06a24eec1d7c7d30246221497286150d95042e24683151192042c087c391072e043c24494491efd043e1c8839328923de2085c39107260e541cb810b021e51240d7d19109124602087c1b507220e4c0878489035e1204a249000835f12241c88393035e432c8c641af814200fc20d839d0fda1fe4202850b288d043e1c88393072e122c2408fcd036a06bc10684eb091e1244087871f289202841c883971bc246ac01e86bf248e183c3c785150ff210a4203410f87220e5c08791ab007a152cb4f9246821f02842758387072e00fc20d839d0fda1fcc3fc8863080a10042858515075e10ac30c87371cc6043a245c1b507220e5ca249006821708341c983970f8a02843ea803f08360e743f687f30ff2206c43184052d9a142c28a859d0b42042c969861922ea26a431789ac821708342758489091611946df8105021606e47f8877b090221248ae871f0c311f561c88393072e1f52464c39107260e541cb89bf26be13544be89a7138e0d443e284e508361f568a68489228d123617383150faa27144dc88b91192082c49f837503221cac1c1848d01b6231a464c93f06a60d344e3897d0c5e1cbc35789a70dd216ec3958903118d1f561738315041a22e43ea89bb126e22b41a9834d137a25dc317872f0d5e1ba42dd90cc915b4cbc46047d5862a22e446488e50faa4cbc45647d587220e5c3ea862f090a235c0a3892691cb)) (q (ReplayFast.packedGroup 6 0x18e0368063040907ee0fc81fa9177147c45d48cd8e3a2fc2464c20f0709142e390850a918f0d4c42146cd8e421b32016c5d70059113603c844c918b106cb7c42a58a6a0a92461c57517f90cde08d83369183084cbb6409d82c6027245fc35f2d251ffe2ed87fe81830f6406048bd822a5dca3bfc2110efd22ee2939604917300f4a3542a58cb20a92458c37327bd065e0cb9630915703acb19484f8c9e57da291d0c7017a3d420eec1dd09c2148a3e2c31905911f0eb3588ab12dd148e0ee84db0f8a148c110821f03ba4bb44c4884f072622e43e1827c8f8b148c110821f03ba4bb43e2884f116209f445cc5bb219a0e4a458c5230442087c0ee92ed07261f143e1c0bb17821f0a427c213041a241a35fc0db284d148e42788c5109e262448c89a50442087c0ee92ed12f6148c1c9821d018a58d47a082810d7e031a427c84f0442087c0ee92ed26e625c40c78906909f4dcc48389830e524a4c45a45318bae5a3a291c5230a62262448c8393118a4ac494c80c68a63148c1c9821f109e22d448380db04121ca495887b5252e1dac43280f90a6250b2427c393043e084c41a88a701b6175c95887b5252e1dac43280f90a6259ba41ac34d26e5148e110821f03ba4bb41c9897b11664ac43da927d2629077629181dd119626341c985d70e560bfc107884e8a4707742918835041e228c18b88ae906b148c39081dd05fe0e144588317106a1afc45748b18a461c840ee82ff106a228c427c6bf070920d62eb83928f1700dc24d46bf8fca21a43f3876b0726087cb3785312709148e0ee88e1062e25420eec52312a21e2c0ee85230726088410e821f0e421afc457895b041e5b3c27585d70fce1f7c94b884f031222f41a082f7106a252a427c393115e036c1ba8221043a22c442781e88f17148c4b241dd8a4625941108523043a15dc45c88bb0f16077439086bf07061f7c45ed2970442087c0c4834107260dd4457894712964ac42eb86a50656212443c82dd215d22ee110821d12ca1afc6bc8d491b2a0b544a3478b8a46259445c8221043a15dc29186bf0f16082c9a487e70fbe4a5c458c39306ea0884457894701b6175c0f4828705c20b6c857478b8a4622e435f8721044208742bb8393115e251c48096cf0bae1e2c3ef88b12856252a45cc52312a122c63ef92970fce0dd406d820f10f20b9617281e8915b1c84b679349114d22ae18088f891530e6c87b452384420b1c0a68522914b00dca4d46bf8d7e1e2c1a98900912300fca2e48858b7609f2298c5bb017609f2291c5230a62087c2e6963504f9213e0a982f4906b190ca15476d8e5217543b68bf68fab15f412a47cf865a0b8417192948f8f03742c547c592320d344bd47c3916a22cc1a688a68f77084c9934783841e59ca35fc95112ca0d3c4a54023841e008a350c72b2ced142e1a796ce872708841c9850b0d7e23fc1b486a112491afe28586bf12520e4c495872b0442082c492834d06ce0b3c164812305fe0e063e183808d7f088410f836325d9142e492894312561afc47f835304160e4c11087832b7e1f9c3c087bb059e048c3e289290a163d4c49c47c5a5e624aa3ddc9430d7e23fc3c1839306b624a43dd831711a91f0e3f3878125e51eee495820b2b7e1f9c3c08221059a048c97947838726088417f82cd028e235235fc94312561e2c494834f11561374997893c872724ac3c1894307260d4c1a788ff0f1624a21c9c783124a250c30a892b0e560e4c47f878b06ca24a435f86a50d9222443f4955504420bfc0a682c687271e0c4a1861512560e4c49c87bb10850e4e495878312861854395850b12521a941c947bb91221fa49a4478b8442087c1b090e08f0718f449246bf8b8a24c2350c14d059d142e0d2850a8d3f088410f835f25d9161600d862f0e0e16146544619815a4d622d0c5630a82160a2cec7212aa60dfa299c0d526b2011ca0f452f84d60d22294c35117a51486106820b041228c2285c221043e1ae41a444e5841a03143bf40fd836a03f225ec72b2ab5006e00d8fd28957175c4a6966e89270944651442b8bae10aa248c72f2ccd123e3e78790891b1644651448b8e6657b2215c22d050d10a632a82fa880b1a8434f878a880355347cb9199083a3e1a1fed5d101090ebe2eb9228873b1c3c2554397832a287a1cad2252a4d0e4eaa9934887230d6c14b82c6870f205c3ee83f92d6e4d0a0ddc35125e106be1fe873681cb07ac1a34029a42e20f2011c5d52d1d006e00d8023017600a445d8bc1125d00a60dd89970037008c1c380e50052006c06a8897035d0e1e0118387017622945e088d6870f23dc0ddc4dd03750b9e1a98b2e8463112422941bb9d8e008a0d7c5330a4207542709166827b18043dd410f842a076c085c1f50301039604b8fb081c30c74007402381c2008c072813d0a4214bc2e6848b0046038407285210a5e17343708391072e121449a80c5021d00b639585ec804704f407084eb02160a24016802300520e4400d8397134e12b44d488cd13224bd44b6864d035e18bc24281bb0afa263caac88bc83770e441c98ecd07e106be4d389ad0e3e263c0d784e30b4225620d7c391072a0e5c9af84d712ea244442789590c2a438a09ec0e109b608c4072813d09b6038411880e5135a22f44c7871d099e268c35181af09d61374488820903224e9c24941af81b6) (q (ReplayFast.packedGroup 6 0x11cc23e8de709023464082898309de13cc2a088ed1c3a48641608dbc845311cc23e8de709023464082803b04520e3c10081f3030204ac3b892370f2a1cdc3b98875a4de39223b9c47d010213d41f18dd300ca263a3abce491aa6198c47642298142027c48f408181025124658847d0102331c43a8cd881031c4404082ff0e061d5c34a820103e6061427784f30ee64feca2482291c0611fc69f949f1c920f947294229a892152ca0d9419001208a402e944b1c92360cbb1847f1a3d1dce3ab80371cee152ca24822b1bde1e5c23f87771a660004a0d43338bee0cca3abc473006e120423e94491bce1dcc68c8757246e49423b9d6e726c6360a040c0812ac6391224ac24f07e502060408773092a21d62a5847f08e2328466080410bee041443a8463091232d4bb1899c90eb13bc278882310361de443892492b565a0a3b9ccd908fa1256a248cb0810326644ca808110ea25ac4838977092a11c423e8e691a7e041424480370256565c3b9875312fd12564ca8875092a26624bbc475058611fc73484891311241e040896b133e13bc27984f109ea2bbc573849508fe11c423e8e69295a34fc08283f9006e04ac71d8e530ee203041f287392ec2388a24ac08112d625dc483824f0929241e7018d3f090a1534973956b120d25de1618976933f08040f9968092d7080427784f303e6258c90c817f090211fc4bb4875932a2664040820109de13cc0f9887512c648640bf847f132a2664040887512c619d4724854b283209244b5487590ea26524cece491aa619d424d496ba892354243ac875006e152c115879510c625ac30f48af8206512a43ac4f309e214342f885f90bee21d44ce9419133e11bc23880ff25ce22ba4cfc0371ab2383c12494a51c91020618c8080933b13cc2788d0a90eb11d415a8d848103198c4ce868d006e02044bb9449115e183a040c57d07ca394c04085f708e238fa040c54b006e08040f9861f10ea1ddc3ac847f02fe267cad084ef09ea00045488a97192e02024cfcbff1a4d26763818711092a1a424ccc995133213bc4ce831917b526764418bc506362af24ccc20109de13cc0f993fb02fe051c4cbcbd717b612b44b14995932e32ac01b89951b3a26643ab923708e249446d44999806e25fc9b18d46932b15349848da908e655ac6db89951aed265e4cb8d10892b39244b28494932f11fca248d9c932b152497f49918bee34a24c7c2491aa125ae33a896a9313380c66c89892b2d263633a85a0931300dca0392a112fd260e23e8dee92ff00dcb73497d93c2277425689e292f7004c9e149798092025c7154977a892380a4bac779101125ce16a88b692db15b41eb47cb891225543e5943e82a301240a8452f8a5e0daa4b5c24f1c91259602d94a692ab12249364951ae2e20024a7c03d0c1d251e2a59684923f3764aba8d6c921f188428a9258914f229c5a5490782063642480c05b124d23b6020849a91970fac6ef48b58eb2249a114c05b00ba08a2459c05d104d22be2fb85f91bce55ac6bf48ad86ee13bc39886af124910b60c883f90846202c4098833085a1bcc26048a796622cda451d54714ba0d3c52f4635828e5cea313c6350c4e14da413c489020a12c441487391036209a450c5f90a861b142cd862110e21e943dc885a872703a407588f08667153498042e585620ab415d954885170ac415682b32a9106e62eb96648043077401081b911960d9c45741b980420774145836506ce06e448f896d13550a2e01081dd12ca0da44a8890112da25520dcc1dd06ce2632010c1dd0696088401088af116a0d941ad88a7115a22cc10587e70fc21a940c7878110e64b0c0dc861502460b3418b88a284b31e6411140218726036c0ee834b044200ac0108027043a0064483895511420d941ad85d70e3a243c476897304124cdc352818f066609643f387df0fd21dac94b87d310f24f2c17284eb133e1d344528577051625aa172c6a507260dd4110821d285607a4172894e920f1af44a383930bae07741a593e70b8a5b44483494783ba0d944a349718442087418992ea85cb0b94428496f8e3a1714a16496d8e5607741a5839312d303149ad495f8ca61a524aec6a30b39256e399844512b307bc2834089841202224a7c6432c0625aa4a6c0db1265252e10887292659251e1c985d703ba0d2c4b2895112aa1714b684945818a0b9a4a1c8df02fd250603b8dfc927f0314945493d842a1ebc0ed493b81d600ba49cc30f27490d7e1af801b04ca545c29b493781a6034446e493583224c6cadd95c09267084495748778a9621dca6c4001800200240954931808a1dd4a84492f80f600ba19dc33b06d50e1e2ea838692571a8c424883b153124a638787010d251e863d08986924f00d404249258ae25b5200dc01b2c890dee00d837a9247006cba8491d80365daa358c01b0d61246e00d972e9233006cb9e407f803601fa48bc01b16f1245600d96d89227006cb3f491180365952486c01b2ac9241600d8be691ff006cafc48fd8036586247dc01b1a8923de00d8e0a91eb006ca024131803604c2478c01b27b923be00d92a480e3006c038468f80361a3a356c01b0d59239600d921091bf006c90748dd8036484a017c01b005d14de00d853691b348644b148d780361a242da975091ab0104a1a48d38442087418890e4919f088410e830f25d5) (ReplayFast.packedGroup 6 0x23b62b188ec9bf34a748f542a79bf244c20cec19d054d0cde166833705a1394e5fa8bcf06a62c8a5b3c42116ce13fa727d4492215131627184c5090939268ed91fe958b11d42664815958a2ac453a8815158139165b68bb7179a20545e44bb186c6227451049dd976227745e34e41a892443a557c301155d2aae5558ac6938f0d9c4e342a783ba0a9c1a34e3f8236081271dc29f0685341e01281a11a0d04ce09981809ab72f3c6ad8bbe8997132c0fd4c1b8e424de21c0cb4718c630bc60d8727070106f69b581bc9c6b45dc777925722b50a9e13282a70689132e26584e28a5314a45db4e3385d2281496d4e2d91ba129a60fc34d183d389e7138e8d08323a52713c41f08363c3a711cb19178a0d4c5ee40298e3e00a427f4ca5994a13c2707c9152d79382e48a8d3f0d9e13c205ac0b5082138263628f189c07082c1c24149826e05240174dada52e36b26fed16f1eda107c8a5437f8e4e0dfa48dc707123537be0a18133005d15ce03685729bcf0e3486c4de183ea02e44724ddf868e06744d983428d77068c0d086ba85fb0de4472802f040a046c17e43ed88fa0fb26ecc2cf27de0ac26acc01d07ad241e48394330a6d05960b28d589943196c6504dd580ee05841eb4119822204642424dd385761c2a6dfc3c5005d36f646f802f022206026dbc05d00b641226cecd9d1ed536a62ac83aa9b3b10748a44d95a2063d5c20f90f69b2315ac3304d85914629b26c1cad715420c0455e4d7f8ca605b26bcc2c1063d35de25084f09adb07c40ff817c9ab311ac25246d38aa21b4c4654d53815a11225bec30116f9354638787010d29352635986b706f5351e38981ff0951246e2dc891a9a8b04ec01743498d660d22694c7071a51350e8858677234534fe48a86909a671c4c0ff9671001534a62dc8bf09a4f1ae4ad94d1f8ca208fa5ebc01d17ad346604083d69a233e9c33b8faa9a1702041ea4ce98ae61d5a66cce350559331e5f884f0998323c40bf4cb582ba01ea658d4491ef932b6090802e995716a43598536994b32b432d853699430f0c2bd4c97aaf2021263fc48729d131cea008dd498ab3d7c33a8f609813589480e4bfd9e663cf420c8f3497ef24941e94bf18cba196429b4aa78c922a9a2d9c5b309e12fae23e869697cf218ca6c468b8d0a1a2c2784bd7804a05b25bcd4491f012cc6347920c935b01dc4d64ae795ce2cc48bf867922ed2cc633b867d22f52cbe10a81da95df24543494ae7a20a440433a90fe8e8719dc29e874295a348c47c74491938e1c1c2484a9987160e348ab4a93845a01b434782f10b4e14da548c4711dd9271e318883f8e5e1ba2412c1cf038e081225fc29d005d12662ab946e854f0a9c29b417b922a13d20b9c17b02e6081224bc9170409078e41f883b104a20cc24b84990de2078c25f444380d2110a0b1d56d0556058c4e344178d62105a52ec377053a21d40174a1f91be498a50eca1d147e0c0451449e388ee12924eec30112c51f0e3e188e0939302e4017403b80761ddc3b093188ee30414928848918aa1dc24e3c42905f615ac2c949c588fe11c47f249c38a8e152c81c49c1985e0c0460449bf91ba12924dec5f7287126eeb8084ae937320b425749b7924613ba4dac0b501621c424d9c68f0559105e2d9841693630e2c03290da935f06840ce802e935b12849d4499f809a05bc0ba8875133e03540e08688935702d420a49a98a9e51ca4d3c37902be08124d1c91b2bd5268620486b52e6a11224cfc02110ea013409880d4933b08644ccc1610301265621892f6931f152498649898166081247ec30d11f925062a38224810302044a049258102249246bc08111ad260e0408e2c8b4f02042d34977810239ca4b5c0811949241e04096de91e7020447948cb81025b4a43ac0812c01182e040860a8ee7020499047578102481a38bc0812dc51c46040924a8e070204951468781021a1a347c0812729046604081188d1b02049cb468981024a7a2b9c0810ae501c6040807089eb020434744f381021a22088c081022113c60408716840b0204102438184160d341c044ef922a1a521f1c0810382566a100c08112820f4a0d7c00d000a0322040d44901021c0c279871109e213d40d782012afe0f8c277954b247a11c472486911ca638247138e451c7e19d42448c7e89df08041f180812afe06bc38184f30e2248f4724869109de394c7048e4f0d1a38fc33a853d0912049c639468d88e20802277c2011c8a0f8e04084ef09ea5602114d313007a515a100c4ef09ea114c6ef41f38ace1e220d7c1af0d1a08040f98481030106be346847308fa379c04081791a3204140209569246e1e5443a847d010237bc34681791a3211cc6f381052ad21dc440d8041045233a4abb8dd9071e13cc27a83e31ba6122456884611afe0adc5f58773035d1a3623e84ef09e637bc34693fb119611f42408d1908e6379c08294951c911a3623e8907090234643468756920f260c23e8d9d09de13cc48393fb090234644658e491aa6247a465c47d11960202483c63708fa11cc6f380810e0613cc38884f524fe258c4b58698845311cc23e8de7010213cc27a84811306346411489070eae18dc4b5c3e31ba612245494907930611f4040890709e613bc11488cb27f5241e4c1847d090234647248d53120e367448fc67d11d9241e7248d530452)))) (q (q (ReplayFast.packedGroup 6 0x210490a90cf018a297a4f6cc9113da03e40628a69167927b690a87e52ce62b1a0acca2309fa286c5198a2d145e05644f64a239462288c4f84b9f973e4d545a753df922205fa9eecd6710dd4f562b9801aa74b2f6c4418bc4a5e3337c97853a196de282c9d28bc4a6534c8425341e38e5213f42808bcb03c62f327bbcd5b1eee220c2908b169eef356c44193a12651066e0cd8f76a79b093c1fa48a5813e22929e1c56b12ed430ea2490c29ecf51247b35333a72a512499953bfa892019a9dec90728e61ac29ddc54b1aae08aa2cec34f0b394ece5648aff06a629aa9d5c4fd157946ae8d59199219204f484c51678cea5a1a861d0c322cd4ea622989c9878210e421889c8a74f0e241c7919aa74b083c9bb53a38bae2e329d0c5d716d94e762a6854b0a8246d29cbc0c513d54e56a24914aa71b0e6c8aa49238e12248a534c4fd14d1288e27e834d1445307e60f8c32a6fb0584253936b8dfe4daa9bcca8915360d3c5454bbf977e2f3a9bbc5d710dd4d9e1fa936707e14dae383870f19494d9e1df8452a41b4834156815b02fd4d7e1ba9754a6b7031407b4ff39e62106c7f95193a326424c2d28f80a68f0c841ab522ba456261a99ec925003547b68f6846ea667423c85f918f027a466a262d3f5098a00bc0748204a28f453c8239147216a1f2c8a6532d8d0a438a990c7070e1e1c4c65249ab8b5626aa19fc0b7067e09a298dc41b083e477298ccc372d362d3a74ac6b71d294b6609892d8a5ff050449ed2ff12791ac635884cc93832704631530789aa54ca8aec21113d926e68ae801d003e26e2596cb2d06022d22913c6790cfa3eba5d9c963179e0c045d9467f8e4a55f4392867e8d1b1a346c29226a6034c1c980530b8d5a1ba2100c081040a0804074802e815f020410280af005d301e6038c2b06023142980c36526014c1e09f92fea60b2fc49a55301827e24f297fc0d301a2237c96c4989815e26225d7c963175e0c045e252278d1a489a479c11511e54bce329869887a30f3c1e885252a2535663ff8d58a5e310d410240eb888a482c07583d4a2df05a4978515fa296457c20c916e9aa7029c6a952f181d658ea977d63d14114b9e0fe8de0816302c410252e582720704040802ea5bf08244f052d38736442a968caf315fa12b457f52cb91062b8225fd69d097e0d0a957d69d06860a741a3802f03ea07dc03d52a5a9aa57f2951c6290c7214da6e3c2b128ea371a950c87501a94a7eb56929b054d4a7655a8add1546581c5314e3384ca591a6c2c2650a6d305616494b505a101c609b8070957709ac719492f8172244449742a7854e442a451c8a31b0a2b2c1a68aba966b2cd460a529988ce127486d5123883a448a949c67912c5123e185848f04554a1e26784149cb35b8472c527fa89243da936c161194a17bc387974d182537566ea83f09227014448949ad935a1122931c56d0891235e10f88d6a4af07c40ff8184a49707bc96f5249828a244291dc39b222148d61cd910ea45b1c0c29b4e59ab960f3c72c857505f5489e9c78536a44b13c44928660a43b2fc417b52198a7e15148a145b58b6216d427949b9834e0202311c7f30cea26e230ec6230a1a187290bd46502513d969438d2c9a8b053c6a24c5598aa3d92909d2f707e148462eb9328a41f2f944998a0ca41723ec220516192d60ac428f9648977f2efc1a78bf4982b458460a8351188d43a6081810521d130ee8c3958320b1308e6298c2b06a62d0a5a9cc2318760d345a9515da2ba0f52903cd2704d65d0a8ffd42917b947b635981a68f4312243d04c21986e30841a78c78a3b7557455f51d78b4e35a28e6c03d2d0d46062a59200a2f71ce4ac14c27967636141a98c26a2ef175c2ea8b08a2eb2f1c58d835317d145a68b89435216d382e2e48e0aa187430c8d29193027a424a8b3d1632d4d458659a8b3ea2bb1ea44925159ae8a1cd42d351578c7e14da8a4c62d0a6d3a3656184ad159107460fa8e8c839307440e48204a1cb1c4c38286909a531c3c6944e3f8a364c1a650c0432615302608b8e3e9247328435649218e6624822f2cb21164e2c742f28b1a8d171a2c4914bfd97fa302420e841f2005438e2d390d2a1b716cc20750d98b66105286bc7ad0dc23842349c72f0d25434e3179744a1974d9c3b945b38b5e16ca7e9ce112e893f3608a965c8d1716d42d8868a9ec30de432a85a6920f146ca6145ef8bde241a643d1e323da3d84643902295df172c5774f6d808a3db27d8c6f326f93e9e3978aee9f4b0f841184d479a8e3292663c379198d3e76a2491111f2f19d488a4e0b8b96382a7c8c72312053e26aa78484867b0cf47b7d4c705613db601e80411e653dae38386fd0d213d067a082e89ed354ccba182e89ec3408c7cd81b522d53d06ba19572819715040654f3d86a6303a705c72f1c153cd6222951098f70e6c8ce457b8e0e1c242bd4c3991ca0bd25a8cc7b18720d4c5a84c058a5a3012768c485099e11ba766d44923593b1e24282cf023e0a2c2374e95852e0d0a746c1ed03b501fe0ee807e9c77151cbb442e58c120b9245dc52d11751ace3598e3a9343176c4d046f78c121bda73bc3e70931230e03b88c29ce702540478e69804200ba2b9c22d0ae5398e1c690da824f14f409347bb8baa1eea0b5c16b254d03f602080fc82b30dcc0ac49058442241247ad5fb11e9) (ReplayFast.packedGroup 6 0x56454c904d1ee23bbc4529088a7eb112c4ad5341962e2f249a08bcca7e32f4cb628beca7df34bc6ec53eba2d645b433a9170846308c422b46918e521a425b3c21918111a465b388830d214f869938f90a79b24ec47d844485fb276455f802315b506869c7922f03d607dc0d082ed00f60bf291bc4a3094a1bfcae25021808200f479b412da04204b491b950ea04340a4bae9020a74729849b68abc9aab08640bf4bbd977a35545e5539787b24a9a5adc9f3167e008c5ad4dd980420f646ec8452a2ef45dc9ee8b3ea6ef152ca0c423187b208c29b3c9d313aa0d344e5533d8e62345207ac0c501e94cce01e942ea1171e943cd884521163b0c81d433985da0ce4278532d9276111a98cc37705514bb648c86b09c0f01bc1f08e06832f0d940cb4bd18aea2f4219dc36b06ee0cea6abcd5704494b962a08e1c8677081419d84f097070d345c1521783964b9253eca8114fa2a0a909cc051b22475a8ccc72306d9464e36786d91195459e5f882a32ba64b5a2f2c5e517c1457690b8084941f27a450c8a0f2b5e2832872c6f3264d248e4918ca4a1c71c8c2f54a7d895a29f27c8c96316ee2c8c5f28f911429430e4fe8a2926aa27ba660c219198142d65ef8a0d00462f1a0cdc19b22a93cf6a24914e9d8f140c2d385cc9bc337841fa4e9b9f9650fc8034c3d8cea186a61ac28b09c5307e06880d3005d2ee606880d3177101c6116806d00e12ee610a8131128528465dc8bc5069a2c62453d345248a525a348c52122b91a16610932711064e8a2f7c1f703de076a2efc5df07e90f061c983c10862395447845df8bbe0fc22f2cb1f018a2842072c24f01c904ee0628a5506a628ca072c685027617bc126826f04ee17941fa84dd1c461b1c07282b7245e1eb2072c13b0bca137412683f50d0a17bc363826f04ee1a449a98f6b01c91b1e4538c1f1d8e3cf2348c5ef0d0a09342f283f502761374711826f04ee09e418b86c70d212d36514835313dd1b1e19083f515ae32c474d85ab19be0d0415a84c5036a2982348cc23114e32c49cb8ad88bcb1a1409d85ef0bca1ccc26e86910c6e4cb41bb83808d2304ec2f286850bde09dc13783190e661a4432a95d91ed6439426e8ddf0701179613c824d0bca09dc13785ef02761a147e982c300a60adc26e855503ba5d14a39922f0a0a4f7c45145e5827616ec137824d0bde1a142f2827909ba133c17f8241062e1b1caa58b4d16a22bfc61a85d527ba2e4451993e7167d30d661e835316b52d3674d83211145203e572880f0baa4f7455f480f986a0d4c5a646c78b76109c2258c2315b22b5c7638e9b07ee51cc21885390d8e17a4436881128921082363c72327f2512411384210f1e203c4088739111a21b461d85eb0cea1bcc3634ec786420d444534e9b9d364fe49ce9449044e465484a8f830f1e1e942d24e9ba7f24e74a2482270f1e1e948c986751d352e962ea85d7167645dc1a98ba48bcb1a1409d85ef049a09bc13c85bb05fe258c9d0844b09ba133c1c0917525de552c19093f9273a5124113878f0f4a464c74d86750bca03147c14e9ba1323e1c2d291988d0b093c09d8ec70e663a6c34293bf21c53b1e12785ef049a09dc6028e9b27b20adc1618e0f28923ba485a94b71fdd3a6e126827704f2383c1209449229e4fe4a24904722ce4552707d44922a137862259212962b0c64546413b82760c7418c82ff152e286e4418a8a8a53512477b43819d3614a458a413b9bc217bc4838c05143609dc0ee826f02760adcb958473266504ee7078ec71bc217bc50d813b04de09dc13c82ff180a16ec1c0814d032e081c55e888326ee2e621c0c4e32a920e02763c30d1bc1383e18b8de182761a3a6ecc93b089128be1e492a69437115c09dc13b099709349e644c5a89240120e2c5d7109904ee2f7824f049a09bc13b827908a60714186813a83c721bc517413b980a241c39a81dd07e20ef4330813b00a63b1c23982b722b207e40ff8121139104ee21b813b029e053426589c8838b17bc602824f049a09bc13b82790b764f6422981dd05fe0fc41d6843908620f041de8dd9063e0de40e28053090a378422c84c509ae01fc10388d91436078c5e744c5843613120e2c3bd086210dc0ee84751c1e07140a581391391383e39a84e32a9223cc46c90c29bb307746ec80532576121459793f5139137661e08135028223c40a289c90346138a40ac8831029065e0cb8dd8927703a449d45df8b4e177c27845ef849e09dc0ee85c90b96383c2f7529da86e18722f7c6e10bdd46aea24919c8bdf136c2f7460b83ba0ddc359933d255d17be94e91ab062e0c34305827704de09e417f84e10daa1b7c2f7838194c24e5465881b5070117be2e485cb03ba0ddc35992ed281a006c15a81f5124a17bc76343818702220c55e529d849e182cb1351ab8c1609349e6868f85fe4e92305c5c9049a09dc0ee860b049e136c34792a2a18323ec228468fa6ce115a305c4db049a09dc0ee826f04f21b7c127845708a60fc49b384370862006c30588bb117a1a3a305c6bd2892019c30590c0973f2f1c4419319173d43068608f67229a455477480332eb943068d593f92eba29a486050cf8cea1872534d3f90a9608aca1b8946946330244b54a2f971a484461b4a1b89fa4ddc5bb49ed98562d0c9aa8b9482b332440ac929d09f732444f684fd09f6)) (q (ReplayFast.packedGroup 6 0xd0c1c08d93215e43f488290f921ee3d5c90985f9021a31fc86e413b827645dc1dfc9d1018a296a0cdc19b0dfe018c1c384db180a241c2dd80210a0611fc1fa83ef1ad226a42d683bf1b4613e41eb87ff1a8913e612295ca877f1c0460a9209271e4d640fb8445272a4ecc1df846d9a36203a1dfc3252d4a274452d86792bb5066e031847f033609541f88de12502525a0cdc47f00c6136c6028387120e16ec010858f11ee26a41df81eb03de1414346844504f2066c59a9394833715f40cd83251152309c8ed9366877f136c4d48021180a23dc03194c123ae163c23f82c9070e241c2dd850708960f7c23a814f077e0b4c14b8a9305e64a84236819b166a2d6c1018f670957031417e446da892443c88390430f4244320cdc19b11460bf20cdc8a303350efe6b485a9180a530460a92132d3a26fa0cdcf3d0cf2066a1cbc38115ce258a1c3cc5b012e086426d8c0500c6060c9259257256e044444b82ad070e1bf41a28381012e060c0c2802112c62b9c2c78d6928e616b413c9248870f301462d8907012e357c3308219030a495c2d395a3242630fc6ea43118b1208ec12a430f92c61c8c52c890314dd07ee89484a280c704b426e806282b328d44f58a27069a27d2031c15900c616ec17f93a082b303940318557075651bc93a812d04ee136c2e68c050b5207ec18792bb02b107ee096806309b616ec0d081fa840727cc5009355146507ee56c89ed2746430a0d0cc2315b24e8c5a641599c660562097c209018a4a22031c27904de018c01080e504065d641d38911025a093423f8d5480c7080c07285570b9a5924bac8063025a09bc13b85bb05fe04bc39993f503f60e049f890b514b2133c54a8a0f128a4d02097c26f00c60c7c13c802101ca080cbac8277025a09041d392e7049a155c267812f02d630142e6964900420bfc1c092ef22ea07ec91782a10e324f3454d82ed1ace0682176cb1727ce2db20d0c38506a61f9c5908387163903b60769022825f155c2e680210b760bfc1ec844b03420e049f890b52682359c60d86f3025d018e18b806282b3005c0288c2880c7018c126820301ca0084137847f074e155c2e685a904ee09040ac84bf078a4aba0acc8a305da05ac1ec816480c703941d38557040617342d4812d04de09dc0108063097e0c642e6938f03ea301474a954906ee241c2dd82ff0482093433088ab1d8e05ac4078311072e359c0ac439794ea297c9f38aca862327344ed89d50956277a076d1e3020a0c42031c31904ee1a141678203049e0904126830d180a241c09684f704ee03942ab947505621984012801f022e046c451816b07b2112c2828ec701da018c0058d131b863704032882686233e6c97291e885db0b3c602830d0561080e26d812c82b321bc2ea85d714f504b6072812d02b209dc137868f0aae053427082cf0756173460280170b524fb415883110e6a0bb20cbc2030e2a11120acc12d0d1e0c64072815904ee1a14167826f0e6a5d6461f84e3180a16a4176846d0515056618c827904ee039409684570d0a11c436f85c90042155c2dd82ff062e13e46488abd26424ca40ff89770b9e21ba096c26f04ee09e4072855702b25d640968397032e59242e685a9077e4fb434285ef09ae111418e860a8d0b11fc072460b951e0bfc54b88831c890efe0728159032e0e5c096866304de09dc2ab85cd0b523014bac847f1a5e138caa48381055e3fd485b88d522e1065e09680e502b25d6413b82790aae0f941ec84532c923dac224847f032d0e5e18c812c86bb0efc2ee84408173066405c41fb8b520ddc91782ed1bbd065e0fb85ef2c2d04b60ac80e5049e30fc2d48c050aae592423f975904de09dc13c82ff025a0e9c0cb85ef27da135c118844512c61c8c9f58bbf11062f4c5e38a09176e2f345e482110d4a0e5a0cbc73509c607ec9f7920707024fac4b1412d82b203941278c3f0b5230142ab964908fe1cd4bac826f04ee09e42dd82ff059e07ec0d485ef06ba08c4810844505da065c158947509ae081c10a80ff048204b430593eb22da5a1c825460b8d0a2054563834f10de2e142ec8c2485db0de417685a683f7138c305961505da07ea305cd2f186913ee58b8b6d109628220f1cbcb16e62ef49aa8b1e82b3093c2e4802101ca155c36f8d3f02b105ae775917126ee412a0acc0e508fe172413b82790aae16ec0ac81e3049a0bfc4b1872302d64aec5978f9111062f1c5b68b17120628220b5c24105fe0c7c0b5847109f1078e126824f02b20fcc072847f0482172413b82790042155c2dd82ff061a0c5c16781e3182644a430984f98d7a321c27088a483c71b7c2e4802101ca155c0f1892303fe51dc99441e38b760bfc5e8897709c2229400541598daa1b7c072847f049a1724137827704f200842ab85bb05fe114c0ac81e325764d349678b2f09f2173c21983a727be081c9f044f9873208c45cf83f70d223e420f1c021063e331c2e784e119224f820acc0e507b2114c23f824f048209342e4826f04ee09e401085570b760bfc1868317059e056438785cf0bba23ecaf786b30946138464888a503c613e430584fb144638d2305cb0d2b262e3a27dc0db09f5056614480e507b21b5436f85c90042155c2dd82ff1a8e0e9c27084d50c16086c452800b12d628c407f80d70f0e0562452cc9114fa175c9ee969882b3) (q (ReplayFast.packedGroup 6 0xb1c04a8897047a03dc15880ff026e49fc188828f289238747ee4137826e13741df88a31ecd04de4e8807d004234bc55585ef12a624cc7d2867d026e4f1a07bc23d013a39cc05c84e311463d9c707939501ee19f493f40b98bde02e211ecfa922c651245bc81b5234a04143d0419d920e095411e83f129324be448385550902067416382f122b1160e240818287af1d9c86b813b8ece18dc09d43c18a8253442c1413b8782025404782430b2250f40108de31c164b143b3855504f209bc4839745180a51cc214813b245e1f2426e86d327ea0e041eb84732892451a3e4cde30f9110a697384288f931554a398907004211cc24092ed09c617bc0e88fa51b563cd21e0c7670c6e16449628de304aa0fc4a4b87170e3224842bc92f9045a0fd4a1e80211c161d9c13c826f08a61f2497a80e1078256323e4c55528e616ec01084730902014c97684e3042e1f223e7cff31fdd1f2654b89cf29622dd45bd8b6d1d962daa3d0cfa90cf61504766476780f61c562c886968de718a436786d927a91b762e486df15dd0f8e0fc83e2825b04b4b25433d81660cf219fc5b7067d1b4e39992f28d771adc71946ab86e21f3a0b1c60902c51a7e274892a8d230d9c5d8468f8e1e246a342c6dd0da508861108a5c8cc3088454943e383d60f8a1afc69f06bd197e10587c88c17077448e45e585fe31ca2e8c5d10ba61e222efc5890a6d04de9e68445026e17ba10bccab27d9052e00a8e828273052c09c802e80ff085c03f4517975a145a2d3c4a10409145e95d83f1283e3462280c07d095708b412a4311a8923d62058c9ab0162145a03dc06309560c440a6807a89570b44188c06300f612ac03d84dd062216ec54b888316da169c5044311862201ec2dd84dd0a0116b65f48bc7069e2eea2d3c5d71f9d14064b18a97139e08444a98fcf0cee1bcc2eb802916f512ae01082790282085449e92e327ee11e6049808d005d11b637f9320878f025c9ba433384222822188c4e100f5081e22981e387be11220cdd64d2c9e04b633c867d23e103d610895e280f701ec2dd819b01ea04b404b8183066603d40968097062209e413785bb00f600847c88963256e081c0f1874509560e1e655834683c7025c95b8021095a078c7ce8c5508f249142f24207866603d42dd807b1f22258c0af8097025a061410387230b7609bc13c83c70a02210443492b708da04d40a2847f070d11b62dd857d0bd10f1e04b92b7004219e433e84ad026a05141e381e38b1e09140f143c7870e47c47d793970bc9078eae59305271e078a1cbc0c527090cce03d80f50b763e441998a8714350cce2dd807b01ea3e444b1826f025a008404b818324964adc1cb8341066612ac25681e3078e0e04236858f15cd12ae7bb90fe88db0e04b24947321f608c493f433380f603d40968097030609bc95b83970682051409a924b0b763e444b1827900420ccc33c867d095a078c1e3838122fe45c42c7824507be51cc49743c7a5c257a400d4397ab3e4f3c9678c0486673e444b1964113ba08441998301162e212c5b64333a4222da20fdcd43233d01ee07a812d05a211fc07a81fb0e6a09e4137812d180a530416882c9022a008419988970436053c03d808f048639cc271847512324ef41cb870705e602c4266439785f64b9c263840b2c1613c203dc2c9052e225c0a78c0529821cd4483839704aa163c6b491d728e616a4179802109c611d456292ed03ee01ec1ef88a327290e5e0a78c05022a008412292f905e20e1c6a285a70d76177a1c3c02107e24ea41fa433381ea07ec137812d180a0b44164811505625524271423d848a4be411f41fb81ea04b4168847f0b96172407a812d05a200841378279029e07ec1bc962d17e2243400d92e709aa25dc2ee954a83f703d409682d1029e09e413788970b9617241648115024616ec01086ab070e07eca3a95ef259e12fc0fa81f7011e0f1c11e807a83f7086c35e85bb00421b7c19988a526524c840fa81fd03fe07ec9678a3086674504887833322690e1e0108aab1a36274452d83bf0e52254c69d8cb1112a15f403e8453031227241f8430f82be080e5f8890c836f0e6c8a5419d86f20fd4089865f1d8d03d6031838701ea0b442dd819b861e2a3a09dc2ad033a0aaa089c3f107ea112c1eb40f581ea066c031838709b625e40a8811304de09441a0839681eb11fc0cd808f012a01f40918063070e136c2dd8021059204546a2825104f2090c07a829711462b9c7b3939501ef112c10184ab16b503d61c38063099e0b2426d8c05120e16ec01082b12d3a32ac07a851908964e5407b8d1b246a48ec5a894871f2d03de07b912f22661d14a4386751eb2473482140f58042395406b893b02762b9c1018b5b01ea0bf209dc46d01ee1d14a248f592222445433a813a81ef274452d83bf01ee08243b39291036e06445548c4106a6323a0cdc387033625ec03184db180a241c23f84750b5a0fc41fa844b07ae4914acf844d04a916b61c3819b08ea11fc4bd806309b6301448380211ad223dc4d485a90b5a182c37f850307de198492283d7088a09149da4661ab3e2a1c1a1838121f5182e26d89a90042301447b8387033611d423f897b254a018c48385bb0c164914330850707de07bca2a466188960c3c8ba82fc861f0c3c4e7460b9ad216b42d489a908ea11fc602959f150e) (ReplayFast.packedGroup 6 0x2ccc5498b5298371cac1b783010c9249743c14491974e1242609cb4314c6304644b8c0b978e2c6c1a68bba967302ec12b827c9667302c5998b3898170d4c6084bf3a6d6128a5f8c1ef03fa06025e5c0090cf52efe2a39418937311349a2497b85a60c2240cc03d2776145499f48038a964aaa197c32f0529040608090e68f3f01bc1ee80988e7752ec4bf410192f643d408090c9008a151c5f98bbe82031cec86a80c121be2efc3c787a502023d54027826d20fa4ae419080a512f643d42cc83d924661fe46c7845708a2109c21b84070972137426d85050a061e7c9508d7713711cee5df878f0e721cea080c97b21ea2efc3c787f90e72040476a83e72a62437c06090d50e77200c81f847121de2554876410197e225ec87a8bbf0f1e1fe4a9890df02021cec83e41019b1a2efc3c787f917e200f43cb876112f643d42a3953121be030486a8bc921e6524c7ec879b100640fc761838b00b602f43d2945928ba496cbb2827f0502302c0c78209020220624bdcbbf0f1e2f2c401903f1cee3b5402d803704de41f413c8f5517e2114452e84271fb2302c86a80c121be0e344bd97649817200c8bd903e97e30f641f290d5179243ca5e5d0c9100640fc5e590f304a23b540228bbf0f2e1d64b734bcb977e1e4439e87970fea200c81f887d1daa0934859927921dd2efe5df8f55007a088a5dfc7bd21e64c44a8490c89007200c1218ed4900709148798bbf179243542269345047a200c87a4bbf848209148798f5521ce09d41648bbf179243525dfcbbf048a11349a292f7089643bc34b88d8979315046704bbf848a43cc10e824104863b5401b94ab0f2e1d649b190d500f2525c226934502be4d7411e870721ea200c7aa827504da42e4164890b06860e0406892d89007113497b84271006439a349c6550d25200e9a2899507b2437c864880310a925ee082847121d90f8e4bd806900260f8c0e586888ebf027c90d875f10be516406683512ed11eae3d587db06b12ef613685b887eb0fc421883f4926f077449b81d0976f0534b584bb19d4e3a3c78c950b1e2d2e9e0ee872f0b0e163498541e383c611125d1d5eb07da36fa5cfcc4314a24fa45d3490b8dfe242a5c7c6db0da21dcc9164b798e4e1a02079c20f01e52dd627584e918dd2dce01e948d24c926b60fe89ac96d317542eb8ba285e70bcc5184b5b8e1e39942244991871e26425a6c3e108ad25665a6895896a31c5c6bf465b8cb63b3a4acc44b077a49ac4ac844690df21bc3f3876b102e56b407c4b4d88960ef4380870f210d04ee09d83f494d31b145344aef87be5502562d5fb05ee182429b4ac18b360982297c2cd0a5d1d8e01f8762866b0cd49a44aa9acc600b2553cae104262afa552c54b1aad244e0c1821912252a662b683df1b712a5604592b6952718f403149c99392583c8e14a7b86e60dbc6004a5d80a25b7251ac3a700a5289e9b296bb2725288e40d846094371b14bae4a0fac6e4fea0d9c1b3075527d628d851f19b127b69c88f00887b15c421e4893a0c6224a4eecb49186231841738c6688df3afc7868ead1ade3c9a08cc4850232135c41288dd08dd27262b0856720e926ce2b1823692f33a1c05e8ed2928b099c13e494397ba17145ea493d8e021c24374413382b604ca378c6f10d0124be2ad8d3e92571abc39886e8898b389c26246dd8dc21b7241fc6af107d248e05096cc923b319c61983011815061e2a68186923754749204919843a01e4017438783ba0e1a3a1d0c7236e46cc82e87432225230631b95c691573e4c7ad9293080122960818e1c8993132405a4827a63610748ca48159b3a3dd2407c9390302056cae3465ba6de54f432d92c08f9f220c61947c9845655148c043d791820f5c56344fd945613f452147678c8e2a9a379d035083e3cea294cfbf083e3caa272c14d26b1131677f8ef5083a3a2a1f6c02508d638b21ebc21113a90cce98c89b2864b1b9c03d43119ace297a17ecaa5158108f613b8010842f02344a141b786662f3a090c02f08e604820cec4e503ca22520bdc19b12c504ee4b683ee81db03b48b540b98b9205ea008c011013b039423e80628023004405c83dd07ce094404e8ca307da01ea04ec09d21ae01ea05cc0110172123423e807a81ef1d6400480848173008404e807b1fa6172495186f30b12095204ec01108fa1c5204ac24504860fd2008c3d70ece18f404a8251048a1d9cba285a907ae04ec44b8555120e09e413785bb004212040298011013a346c93f80b9097e085c95780771156203a05ccd1b047902762be95cb1756276404e96a7036e0bf422594ac813b228c4a984dd15c1004613c809504a21d9c09d848100a60f5c1638473048a5d142d488970aaa51ccb248c05120e09bc2dd8021013a004410b92af07be0c941df8cb080230ac407f80b901ee0c9418883df28923b5c8838fdd0022443207bc57d13a2254c55584dd01ed02e6a3e8fa8813b2eac04e80b901ef228c3e79449229a0414a3e40b980a6481401081a909ba17bc05c8207005e131402a915d0a5102563b397450b520f5c09d855528e65924602890704f209bc2dd8021033a090c0478095097e03da3d0c67d026f158c1e040f7812a023c44b8021090211cc97680f7026e346c93f823d847a1374451423d957e220c6104137813a39cc05c84e311460bf422587fe81ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196e08185f92acd0fe639c881b076a0fe422f4439820a326ca6941b387ce31bc2388ecf0cb6381c0d98439046121366f592450559209e45e8f950b76209c23f901b117a3e542dd8827109a11f495a91de8a67058443a8532917b22f4a249194917b233c45e48d387ce0f8e9e99491029a0f8a467d1cf119e3c34abd855911a5233e8e788cf2842234e8ef92b51099233e2a383d919c246e245ec47f203522b6a789240909b11c48ea46318f2e0104a3444bf86b612fa248c6310921197e469865e8d5322f459841958d520652403c1dd17ad1e9e1c794be87c7330c1f1479f80725b9a187c8cf061d0fb600b83ec8f3b330c4cf478d80961e7a3a5c70f1359192e1cc8f6c867b083496f411b82360cf225dd31510764a5c9588bc1108221a4394942d0e96516490d85bf0bae17b429d88790ac61e9c3ce80db126654a41ba84e724fa213432588132736201c41984bb071e1e3207ac21301e91aae19586aa823b04748f640eb91f603aa0b1c55102c514d629a9166843f013490b40af843e02ba346c1dd0d1912fe0ee84be8f770ddc6ef469f8e3e1a7a3bfc53d18791ae69159582834b069435c96468df70e6c7ac46b3883a4d3a248c31906ce124232fc65511f9177e39986991242347a1c8c30d0721177605d877e8aeb0dcc38d86490df514ae2c785de88831c8c38e8c668793082410589d486bb492c22441b9841e06e20bfc23d17aa172c1b3809d02fe49d4b59417f813a2edc6158a370e5616ec0bf96cf0fca21a4a168b9482ff09bc04e836703ba172c2dd8a930d66586caa488bf003607dc4d5835d11f605fa1aecc2b08a2312496987bb180e313cb5c8acc82ff111422488ad08ad03a607485dd088a07f40f7835d02fe14ac58a835d0bba11041e4844501ae07bc07481fd02fe14ac17f85750cbe4eac56a48598e46318c3968c308cbf177422281ef01ae0d7428387190e62275c292851b0b9a197c10783850fce1dac566825d017603e232fcc33185617148f54575a7f6141c26d84dd0e32133c5308575172e312c51c89f5120515d655e8ad30cbe2b62295c0e90bba11042b6857904a9065e13b82d081d303a42ee84410aea065c48b43cd8262287a074c5dd088a03a40fe81ef08820f341ae824d10b256240c0852b11e121661ae851b0bba110422281ef049a51bc7c7856d10b201f406b93531946483a4bbc2d11bde4f4a42cc5dd088215d40cb8859122f25dc483485990b20d7448b851b28de3e3c5ea49c389b6190248bc5dd08820f341ae844501d2065cac4804724ce267c126852b143d21662ee8441079a1114074835d032e14ac42c9589008e499c18b899f143d216628d946f1f1e14940fe81ef0a56080c12688591227346c96948599bde0602422d2c51bc616e2150cc87054209241f29028849340a442282a10aa60eac00c801504a23ac422b89130492323c7e089c328312116422845720512116819884520720a8491c8f3f26261e3c39c8553075600540098859203e0a841288eb120522a6423884cf202e40b4208805d0912109c1da4859908a40e415092391e7e10745664845854209446478eb0854334f41508eb1108a3cfc42c8c6f1a7a0a8475888451e7e2164814845708a206cc80b8d8b2072136c819891713ea1224238902c93eb312c2e28c5c922f11c476741b38042012c03781b30f3e10e40b082192446245c950485985423ac41f39028908b40a41508eb11cee0f9c81c93130f1e1ce43fc8cb1202e1144213958319b11986126899c854340dc655821d054240e442c82ff0aae198480f85ab2eb209dc7d382d112c619f48194661854240e44fa805500ba015c80b866104de3f22330d029206e32aca55878f0f4a2114a4b8579045a0a8481c885905fe155c1ec95a707aa198438c87b093eb529c81b48599a263fb2335c66b10b25b9a150d03705423cfc6898fed00fa27d480b903303061a5c33e8ad707b240a24fac53b006640cc2d6c67d25a90a8681b854120520a8491983d919c2405a150d4ab0f1e1e946558d130a3e09d47ff826d1f9209e481c804f28da346406a84e1043a01f42d689f50472239401792d905424de22d6c10121c20c8c5e185c50b59346604d802515820c8419182af0201344e1208caa91bf02b401080472e2a31bc46f8824802309dc008849899b3090c7e04cc7ae2e2022658c3d9018254c480f4cab92ca3f02648c4311f3d323e031807d030609dc1688a8c990f51248074c7f883a4062639c54f2c1a164c9e1890698df5624a48806900d62092630ca871a3653bc1df4661a4a61984ae54c418ad2498c2c94c3582ce0bd2614c3ed0e0e1c3c2dc846c984f372c080806d059236d416a94f2832b06549dc4c258a221434a664c21a21a11cc88a46a78e3a1cac1ab428d8d4e0a349d84bb592c62ed41808bd2983314dc609c23b260930462aa9192977300845dc4479842a008459793f708f24aea1b0c14106c1302e10a8141063a06041b0c21500420d8473592e301a6237a2d3c5a709e10b2e165896285e708141a382f309e12f5e4d792ce96a744c48918f5c96a31c3c38386ff0026005c5a8498997ae2622599cc0b182630441a68abf062e2ccc6098c11069a2afc605834b019d2cce5998b530c7a302a549cc0b16662d4c31e834b1816304c608834d157e2a4c0674c119832304455a4a939816) (ReplayFast.packedGroup 6 0x3f6a297d4491fde3fd4abd851b07ce1e34a4086611699018e2978ffb0c963a7ca5587970fea08f434c8ff51ff63a7ca55878f0e721144213952d1fe211f42388063114e095234cc87d1fdd192e2978ffb0a8209e4798803d049a08f412182271fb63ed43c8873d09323fbc93c8ff88a5f09442898fef04f2192c2a68e9f044e1e5c3ac82450f3e3ed2289c47d04a23a7c1228fb500b6506c150446f8c6e59b20bec08b02f90fa623786c886f323dc494437786c624aa165d14f19ca45e20e2c375038907fe0058b6729ad07e681d92b920a507c6005804f254106060458091135d01b612391b280171e84289806d045a095466185130f420fa49df81ff06ee1c140f883790e261a64238847d094e002c0c093fb1356136cabd94d70a3e0ac46618a390a261e84386837703f20b342978381184e37241658d9294734efc23f85130f4250f428983e9277e07fc0f8871308e21374253800b03024fea476c6770541144e28988ec93eb00dcb4348ed91da27d41268cd493eb1e8473e94ab0f2e1d64036805b198626b649382a091db27d43d088ed049a332c01b8227277e1e8423f8471135a34d2476c24d00da158c476800b0cea1e2a476ccc300da32744768675001527d63d0854119d526b63188e5a8f43093c4d685470f424efc66189f519b63984238863119e127d666193bf13ea343423e84711b6a4ad46d349f584a207fc0f8817d13e926b612789ad1b621e8467e825103fe07c40c289f5a77e1c141bc871308fa11fc34a8c60935b093c1f493bf0e0a1c4c13b8463187e041c23e86948f434efc2a983e924650bf617e8aea87d31e844d693bf07d227d465d47a1935a1e8465d806d12ca28e23d0c9ad00da002c1268da50f42391a51cc9ad1c8d27d64d6823d00da016c7258547199d26b611e93bf07ca0f9c036822d04aa002c9df847f00da26b473c8bbf199526b6a64806d0ac6126c33a85412832327466a94e11a46329a188c3c9062126ae38281f10a0d267e33a91cc92f7022c048802e926719e430e491b8e56380a45ec41d1179245e36194890801243e269841091a7130ca994119839e02b426194830f0e14b408c465b806a196a45ec599014249649cf9718814b0c8c0528ac09177041448d48ad9dde3c8c3628f2090b73df40da914a904f082ca7a46f18d8a150c4874691a3a647cc20e8fa08ce31e943dc85f910b507ce1c581f2850f175c143456786ce09f2237c6eb0de1118e2e481dd08c611bc63981dd0b92153c1278915282911be2a7927509321c4c0ff84db08e2129c5d6800b27f6018ca1d44638a9e49d424c90d32546118c127856d1ada136c6994463a1a630421ead27505a10b2e33b82ca876311f412383d508c611fc1d84463848e4ad423180c108e24702231c47123c90f568f880c123950ec681280c12025091e4138419083a091c7c183af875e11fc79d43af875e11f47d743af8fd618c42388fa2848f019c01888270832091c026900b075e46d413a9151235a151c11586c50f2a218c6fa8df1110e18742fa85f30ce209b4914846321290ebe4138419048e019c018804d2016151c1ea4067904e1064123919f075e46d4237854700ce1e74805804107a9019e0338c6f04860f848d6905b231225043c7873912aa0ec224fc2bb2ad911be4138419048e0ebc8da846f0902402a237c8270832091c1d791b50a8e3bf401b83d584561e5c3bb9569020a0ec623991a6875f209c20c8247075e402c1d88efd07aa06a495683f98f2e1ddc09443d5904e106412383af233e0ec48058efd0fd61e3c3d280d5013602ac84a8ac106421e5c3bb87f90c2a019c2cc84851112040c86288bb113a51d41ea94a9080e12e427186912ba90f5624294d50a0a3b44950849f254d0ec68058615076217dc2fc91a7218a0f5470a9267212a026c3f5878f0f4a2b041909475113a0c34a3643d5823e008403381c7039e076434492e3005d0ec63f5879510c6221c13a9150875f209c20c8247233e019c23a91ad234e17dc1d7879d18de0f844a091890f1e1224ac3800907f10ebe23a91a70bee3bf401b827529d64542123c47d048e47c423f8471204a4ad48f240f780821faca2580f70f2d091e2a3824708fa11fc23882a118b247da123c3b1048e0ebcabd83e708e2147c95a8e5b0fd631bc3c787970f2a1e943bb87d1256604a400680ff020606a48758e1524ce42a405480a7158205cc1909137117a0ac21d7c3b1048e4ad43f5879510c6151c23f804f08fa0f5436288870bea17cc3f5879510c6187433887970eee000409481a901aa02ac6678ccd19920ebc23744638bae35ba1eac275071b11c48b9424788fe34d412383d92466147c238902b071a3ab41ea8487248a4ab42fb878f0f2a206c431943f08c6221c7eb80ff1ff60ac41ad82ac87ab0f64919851b1a6a013c1ea801d00e601dc41280d4871b0f64919851b03665202123c547076211fc4138599071a404c4568ead08e240ac2fb848911a61e3c3ca878910c6159c7de82471fd219e430f48d38bee09d47fd93172122221a456c3b108fe404c413803700ba11c481585f709120fe43c7931687630ec423f902e876311f48fe83b10e6f11c48fa43fb85a608fa1d8c827115a0fec2fb810500820e343f58de70f1e157440d873708c6015424383b123860f641ea48cf8f3a234a45ec67912f5)) (q (ReplayFast.packedGroup 6 0x19e41298db28fe313b4274856d08620f3c2338c56849300c412487f11bf600fc6308e1b1ce200c408c806325fa39ec3f683eb0e7231ba3f8c03102320f641f28e1b1cf65cb47384249823209241ec83e507ce1fc423884ed09d6257c3fe8c5d1376386262ec4eb09ce19d4a4284af2e0a38324afc4eb09ce20844169713095e19d472e47f19c2639b46628cbd2909092608c854309da13ac4af83eb07be09246578dd100ba0ed43b1d333100109264af83df0232150c27484e718ba107c462824918e63812124c03f04921fb439c81190a86231420f8c5d12be0fac27684eb076a0ecc62580070a1e32dc3b187f103521af4633844b1b0d257e08c854309d2139c4af8df518ba107c4628e3118e7130c633844b18e9257e08c895f007e318412480632e3e1fb24afc11909d6139c6398caf07c237444af8dec98e70464b8d94aa98df312c6684c6789da13a4275972918d1318662e81190a92231401884ed09d20f7c6338e7b18c238c2633c1190a92231401f803109da13a40318e711c5e318620f8431098631aa62ec119007e4c740188e5f04921fb439c8c5d1c1a0f7c72e80631cad3176a428c4b1cba0fac65f49bb876a0174666495f8cea26eca4246239ad65c946eb406389d6139c03140f78a7a03da259c46d27e5076e92a948480c7188c97e4031847a09e408c803100c60396a248ce680c7046413c823d006209dc03194491b75018e08c8279047a00c401e854b04ee09bcb9387970fea12cc62e8c6108ae039416881db12be52cc6d08d210cf2018a0edc5050b56337c0ed8c672892345a633c4e9036a133c5904c61ae4e1e5c3bb8c611a493176721811904f208f401897270f2e1fd46f6854b296609dc274845701ca34c47178d7109ba0b440da8b2089675c9c3c7881b2e26512423a8de480c713ac27381b509664cec094403184ee155c1d5927508e200c462e8c6700c64ad46e24c67ae4e1e3c3cb881b0eee5c4c6958c61836a04a262eccdd1b3233ca4afcd6b1bae318492342718e66257a08cc1191d0209c4b7948b3889e146428189f484e309c4a248e0084e309c44598e388e7f5bd4082873e916739440608e2118e604647408a5d0542319c66b84e708e2399c4598e7484e331cc08c8e8109d231747008a5d054211c473396f501fa207c6e6880504e231ba633cc671a02394408c8e81191e38e473b8c5d1c01323e64781191d02394473b8e012eea324473f8d01291e5642647d6ef1c4204647408e511cee3804643d4850e721fb4a214c73823208f47404c6fae4a35d2633c1192dd13186926972498bb153446242498a8a546208cc2491c02523c08c4c4b89da13acb784119a9960462124c119006e151c1248d01271639449888e7f09da13a427587390ff2206ca968e21018238e42cc8407001a1184b814249823213b427582491c420174989878f0e720ed2124ce5109da03041248e388233335c08c8d01189633947004c4b8232340401e85471ca248f473f8c4b1c7203047108c5d0486359262ec56109da13ac032822719da0eea625c1191a020ffe2768249998e100a08cc1191c02394446783e7049201042a3822b0f1e206cb7a97028233011c728802107320ffc71c80ad2e2a498408c82a11cce54243c7881b2de90ffe27684e90b3210641ff958b1011312611e826504f930fe1f58456879b024c04683cc917b3c2c78f8f1d1d523a4445e8eec965f091c8f742178026007410b4479841e5b2a0cccb2f033211e261ec0210122022c24b4c27a0ce021209fc13f2e92057495d821506ca2ee40ed4517ab460f7c1f0851698231c749a848278e4e5cfc4134c099552295a3e4c54724d2089a299d26f0f910cc60c783308017002c29941b3801606ca08cc00b023105ce005817285e7002c17945a78016169a4c4c00b1311237e00588de97ef002c6084bf3801631ca4dac00b13692e3e0058b8e97af002c5f9468b80161a2a19cc00b067102e600580b88163002c0584bc380164a8210fc00b043d2ede005937c9463002c5184bad80164bc25cbc00b1c1523ce00588f2904b002c41240af801602ba100c00b04012e0e005926c96cf002c9124b4d80164a6259dc00b22c1235e00588d68b6b002c2da4b318016436258ac00b1811072600581c88b67002c2d94b098016436a575c00b21952b4e0058ca49527002c6de468580161a1251cc00b1a1527d60058bf69357002c674408180160202492c00b1249260e005898292d7002c4b548cb8016232a43ac00b10e91dce00587728eaf002c3ab471180161c42381c00b0e051a1e00586868d13002c34444f5801613d2279c00b09e50446005811089e3002c278420580160812495c23d04f921be10785d501ba21bc3c14929827e043a460c017029e2302477d44922a51e86104820b14551c4e26e8452892f002c10a84968e1b002c0c180911b791c1610c88ee8db30e44b178dee87a310c41e8421d8aaa087430496590a6e1b3c36c85728d9358245b6469981ba036c5848b83167514be00586e10aa214bc3d646618c4a0dea297c23d2c92241c2d484f329c9144e2978ffb2892144c7f7464ba49e54b2297c52f1d3e00dca248fef08fa3fe4150867513ea126c7da85110482192a297d4491fde018c7fe8ff507ce55ec2ac82a10a5e3fc47fc867508e23fdc093848918a25d4c625464b90ee) (ReplayFast.packedGroup 6 0x1fec3f983b3076a14246a040438a1a0e8201fc1e7017e131c02181e1007e13b427484eb0712118422f84d3801214346e783b48713078405f84c7008600fc27684eb103a20843fd87f32a860eca0f3c0bf098e00c42698473049207846958e570a92046465f8e5d07d621c205fc03109a60e2405f850508e6140c12481e10732010c276843109921464040892513ea145c11e81e71cbe107c56d41e789a602fc1c484310a32140c28284c9010227d411e824903c2010c0f38d311ce2107cb7b41e789a602fc1c484310a32140c28284c9010227d411e824903c2010cb838d39083e133c0f344c79c2607841248d1d09a602fc0218871089608f470d9707083e319c7064389817e133c02181e103ce106c20f8e37017e08f426e88ba83cf02fc269804309da13a463584dd089622ea05fc0bf100a131c02140bf806202fc444847309d6139c63884ed18da0ef44d089a5006212cc31f8be4817f010c05f80c503c2107c402824909a600c427584e70042079c5268457047a0ef43778d391c36102408c8e7b0aa212ca05fc80509ce27c402181e109ce20145a7841f09da2d642758b610492134c01f8389017e115c377823d077a130c69c8e5f1c361cfc08c805d1cf60fac66841e789da139c0f34805900a135cb99480589ae320427384e909d6321401884731d9e2bd237ad22103b51bbe0f080430836107c11e8e3689a700c426984811a49134e01884d308e638f2269c04303c200c4b7a88210fe6220472685550dc2561420d94731c49131e27484e718ea2d8c0628a4e88cf1554a394253886201bc45941e1836621c411e8dfb008606cc1248871100a23140f0825308ce13a427384d709c21714646446789d2139c26b8c7484a7010c1248805036621c446281e109da13a44ac84df047a37ec2698c6b0b8a320a0f0cd1709da13a40f0895904a6133c635425389da13a41298b57047a37ec2e284d116b9094e01884ed036a03146dd86e5047a5cc452441e189da139c0f081e796b231b40628a4683c300c430a86f509d207840f386ef09ce0ef46e88253148631d45a781b51b761b9463c84670d96206491f4253804200c427484e711be2d8c11e8dfb04a617142198409098e2d9436d86e509e22b4ca8b8b2291bf00c427381b5018a36ec372823d2e62294a462c871100a010c27584e7118a237c5b08c71018a293246fc4ed09d6112c5aa8c69018a2912462c8710366201427684e909d6231422584d318f9231627484eb09ce321426c8c71191608f4b98487190e2010c44488bb89d2133c5a28c4d018a28ea444c8710086139c5a38c4f018a28f2438c4e909ce137426b8c5e903f112c4874819989615243fe97091cad20160d98ddc8c4711dc71e440b890637421ffc48300610ea6a428c4b19990e8e23d80308087010c66e8249890200c20edc601021a539a021c1b319ce010c018847319e65bd441087f32b5233ec2978cff0a8a0e820d9c47d006104660ed94a080c716a4279403180c606cc018971d00c606cc1d18cdd2e2204620d9c03108e20e8c01882492622046427481b3075234dc72e803511750ea608c970d07460464a9d882910365c4c07b8d2a83670924018931102320ea472e8e57197e5cb41f3957b1c1a0e7c28d81b329010ea61d1824900624c4408c9713103a20ac1d4953b256a34da1d4d2b51a6105de06a817102ee21d21d1c47f00630464a248ded0062345c27584e70fd61e5c41784b081cb02b40558622806311d408c8031289237ec6f285f72e26206c43880e5110e36ea072c0e528920e8c68b81191bca5c4c40f880504d635acb928d031bad0e8e08c94491bca5c4c40d887110461de42fb8ded006237ec2a181051972334c44486791bea5c2c65740398072010c64f439fae2a237c26e8435089d039603180e484930464a248ddd04920e7c71e4249a89211c46ee406380c604640188e4d0752377401f8543083e0e8c3fb8799049238f43f584751a490ea612484711c7909261248ddd073f11fc95a8d24849300fc1cf40638492018c1d4841f07fe133c22b43ff89d231321d4c3a908e220621d4c81907fe04641d48e292e26208c3cc847f0fd634821d4c81900c6092427584e70182257c267844f08160ea463884eb09ce135446243a9889e268476788e717ae0ea44df495f89d213ac4af8b75149617140628c8909c22d7a4afc4e901825ccc7678adf13be13740628a66918b1714645481987fe375c031824902325c3c6f288d3098635ac462878f0f4a516419088191afa51d4aa792a70862113c2818b4c90330464124806307fe375c40c970f1bca23143ca88630b8a251a462c7eb08ea345a40cc8192e1e379242bd7171045206627484c318990ffe1ff8062873f107c1cf47f189da13acae644078cee2062129c41d083e375a031c0311ce200c40318dfb0232094c70d87f119a25cb473d8553080d1fc601882531c36152627684eb09ce017464c83b484a700c40318dfb0182094c71b44078062018cabd8dfa84a700c40318dfb04920284018811909da13a427584e704a614e42a98e7b0cea12bc414882d0ff2215cace840684a700c412984711cbd094e018970724ea34e2031c249006204642a4803f1ce2018c4628e7b1c6e094c70d87f1263a397a129c0310232018c73d84eb09ce4bf43f687f30e7220b462584af19a2))) (q (q (ReplayFast.packedGroup 6 0xc442eb8623146628b439185748c472cdc0e9c0c527ce074c0c78c168bcf2e444fd8b93171a2c145bf8723018a58422bac64702e914261f2855307560064127801508ae1c144e783e50aa653b422b89c307ca154c2319311020e0eac00a850906964e1c22b84dd06ee388a2acc503119514261f284570aa653b44e1824f07ca154c2c9856f262249d41d5801508ae114426e80190e0a0c442b5856929da041c23180170afa15642a180c50aea0ab415782fb06ee07f4620841524ee1c645378509271115d690e8a871e5e51ec7a74559962e2c042a4c20f1551150e5e38aa916e1118e1f2855300c60eac00c801508c61a1c13b845707aa13743828a5915162a6c547936d139d118e1f284628a7b025c95b4517953a2ae2286c275059d08a6082838f0b36151c04f803d04564aa499f82290f1e1e5c3c980db0e3a1e94bb287610ebe5164a2e86a5036206ac365888f0ed6043402c80fa86e70dcc1b7837117f114262e28a9a89db1d9c556864d15e113ae06d80fb26464e62257c401095e3e4a274cf37200a107c81344d388e211f426944e78a8e2dca269d57b0a360f9c27383950a860944093874509a652043c6899d08ad139e73b8127227211f495a839489a7010411587910c621cf488c9137098f19d4a9344af8cea091ca004461a8961e5c00488b488bf136c22b4395824e11c489d810528fa049ea248fdd098e049c7f582771fce117c23e82a0824f131ca248fdd024e3cbc23e84610541049e7f4853b1fc651247ee83951d3a52ac257878f08fa1fe409382a0898f3f8ca248fdd26220f9423e8f2f048a27141508fe71f6617dc2a592650f1e1ce43fc84c71fd654c47f080c112aa3f7a263cbf30cc6253a129c3e104a5018e03186291809118e13b8462895f3f8c1ec8ce11fbd12a6010851b0a4a304a1cacfe92af61564150803d07ce49bc3c787f9024f54c47f08fe7024e15f430a86970cea0304628847107ce3a747ef86750a7a0e547f24127883a107c7f08fdd1fc611c40608fe5024e3f7a230cfe704ea117e30a82d108bd0e561ca975e88bf18547f48697289d06f60de934888b308e461a444f950629c453a440b8816298a21bcd492589102e5a1889716350ffe9b4924281c30c74b5c8451012e122c07085910e2a4bec24188c307e10fa638e83ff10f60fa4340888d0df259a21ffc71d10ce222c2f3410b83d6042a192c4db064a115a1f1c67500821fac24d87950a22218c66943d182b6307a1e7c7e9017d0eee0348448876b111c0fe84a884030f4454c84310026007c0b4844f0992141410043a9a48a371a0bbc04d02ee4a921d1c79d07c50e263ca85150e810a4e01b967c84f7034c02942598432269a125c86b1281092661e963e843f10dc1e741c59d1a2b1a018c031038907a6018857483b700c460d41d380624d7a0e5c0310d5507060189294836700c450b4175806248a20a5c031285504f60188b24826300c43b7410d806207a2072c0310e8d02fe0188850810300c4424406b8c5618ec47d404388a62b4201fc06b27a500e68ff90e11c4500c6a248043006237b42ac8043007200fc7098e4301ca37b2021c0bf036600c4021970708e63792021c039007e00c402180811a4a345c68e855901cb0f649194081808600fc04081cb021a04f40ba83ff01ca32bc404803704b1043601f81cb26b102060218249007e0434010814b03a60704040813083a7010c086803f26b2052e01f8031014e02a44d387a308f611f40728de50dea35f2086c03f021a034409ec03f015602b4018847b0296120c15e82c51bca375c6b58d7d027a36ea086c03103a6120c018847b043e379415e82c31afa366c124803f009a043430081db10461f0414982d529aa24646a7421fa54a00fa0e9c249007e074c0ee821e849300e420580308087010c2398030808713a427584e7049234ac02184b1000a288c41441e787c201bcac441e18aa215b4a6e4119804223c205fc4eb09ce1fbca21404389d6139c25884e909d620a4416881b0fe6010c22f4039817e079c0f0811907521ce43f68039197e21f472e4039874604640f0803903ce0ea439c87ed074214fc7368549199904660f380bf006204641258e5d08f634da125cc8703c104660f0811903ce510c3f687390fe2090c6ae41e183c237b40f38df5290a1ff441684eb09ce12c20f3c0310712079c303824b1c9a08ce11e806380c61b8c13d81dd11ed018e119890700c509ee5fb86cf09e5092e01881e70c0e00fc1da824b04f6077447b80630a4a15ac48397470d9e13c2031c8f70aa25394031853684970e2473884eb09ce0eec668824b1ac232643f843bb8712152473843b587120fac11e8e710a9233420f3c389017e079a1c4c25103c20e246f68549195d0e262a280bf0062092401c83a10fda1ce46258473197d079e01f82791cbd07860f080310ab248cc01f41e1806202fc0f083e70c45078601880bf08ee395c2a48cbe817f00c422c81e1017e156472184831a6255ec40c8cc4817f078405f8dec83c313ac27381e1103a20ac25841e1817e13b427484eb2dea076c230845f001203fc28885f1077620043fe8749105a00fc01884eb09ce12bc1248d171a4a34242ac93111a6e55ec33e8c9f1a1e1bdc15b951f05a654a468240bf89da13a427580bf08c2117c00284d2817f13b4275881d1042) (ReplayFast.packedGroup 6 0x1e3c3cb87a50e721d840b2911b249e560a0b2c019221e09dc87f81dd04de420c7af874502ca22440df81a9224a16941908b328387058489e81c3003244b20e1d5f5246906fe2b68593004210c454c843d08aa5d3c00e8271082e13ca0b2c56d221e3d7c20d8201224905860b2912d1c820f640b04165a25a070c89f81bf208a52ac3cb87f503a605948878d8110aa07320b2c1c3227e15f403e874524663d7c20e81652249074e03e8745246a49d40c18acc839b446c4299124838744b40df90450e8a15040e1823d295648cc52e878f1ebe049c39c827708a2115c87f842709ba06d4a9695e1223644d4a4b8b1908ee5a320e1d10f037e411411e94ab246a1e3c39c869b224a214c325911a837f15f42804165a27a3b8406081619792446a09dc5472225039ea248ed6816b114c09d40af83860734102400589b6256411e84f7090e05941e283c308fa02bc26e86370c6618943299353004211cc2408537094e2bbc42681f50da61a2c073968906d60e042898041000902be23980b502c202bc0b2847d047a0dcc1f092450902507c28981bf0582049c68d827517f902d61b98165099e2564b5f80b52d561e1c28185a682c305941e2895906e62bbc23e816108e651248d289932359058627b8487096220c43cc816508fa0dcc020823d078a25645779689044d035655f89d916562b6a002c0051f5212c4414882d10361fcc1d08e9a800b001425890e928f90016418882d0ef21fcc002812a815f137411480af069605941b983e100420f1426d80d5063e0e040b095e9241a519c66040d5815e0bfc1a58165078a25641b983e100420f0c26d84cf0c7e18b415b82c30a6e507c18883410176535406a801504da48bc0ac8b351666069c391898302a62e9434c81d281ab02ec1a58bc301aa054ca338159166a2ccc5d286990e46074e64984791726074c5a043418696312445140af815e08a62399244815f13742408473069605941b983e1078a256401083c309b6133c11e850304521c1c3878657015e07dc05a8341135e28d41a2826d0f750d1631f82c70a6e5aa42dc4341869628c41a040af82ca08a4250870f0e0e0dcc281895909b60814aef834b015e25ac1a0c2c7070102be10283472a4a02ba114c3730a060d2c0b283e1251e2564010847d0786136c2678b09094e0fb41d581f5068a1c2430286b70a6e18fc199822904da0d021a2c4f1068a0d1c304961f0b62455a1b9c02102ca11f41e184db09ba141c37f86fd08e6120425383ed248a07d41be837309960eac1a286092c3e18fc9d6853687570e0431683a9058d0dce23e84cb06e50df628386ff08e64b04922834b1af20dce23985070dfe4b0492284dd08fa136c2678959047a244c94f846305f908a62399245047a2a3c5438f5a82cb11cc01083730c7e2f5cba983ab03ea4a9caf3816509b608a46e993ad056108a6239802106e618fc5eb84a30e1e1c1c240847d07564a9c2678959047a0fac1be84a30e0e48dc281823d090e08a41cd84ed2d5e010420785590a123dfc8d49191230a150c82b4559a18e42ec85e8f51207a150e2a389b08a135474a1f440f83ea26aa114c959047a121c918839b09da01041148f511ef23dfc2078f8084530104b5786150452480c8d490c72316103e3008770845346946f491af0452424a1f5c473090211f42678959047a121c207929b0a120faca248f810a4646948d78857287d1426a2484ed9e66403442b8e9a87d7121c27b823d246e11f424084b1106220b43bc875b0fe60004284968907d6481404284ec8a1355a4002c00507425aba276d205294625e2207c47300420dcc31f8bd709461c3c383848108fa48dc1d58165047a16e420783eb09461c1c11e870f0b72008413388dd04da28d2207c3f104ce39ca1b9c47309461c1c23e84dd2ea60eac0b092a72bce136c267895906e6384420784ed150e08f418f8f5b1c2a499c683838106d649fa276c3ab02c22a3a231c9d114b60efc5958acb27ce113a1d5c47309490df694d8bbc86e711cc23e95e72ea64c3c1f84337957e2b944ae8ade86632afc572893515bd06fe543831f024d02263d48702803302246bd873307ca154c12783ab0032161c4db852d037e0f942a983ab003243020dfc3e50112161c0df8451011235ec39983e50aa60eac127869528de49d40c18b5113161c5c00c89b70a5a14141988205066e2a32198c3e50aa635ec93a83ab003202241278733136e14b426d84dd28de060c188898b0e2e118c2be80d7086a16e413288c10702150c4e78a8b14b20314a1341bf87ca154c04485871af6137423183ab00324c4431788d709e618dc6a4836b04f902261f284570112142412783e50aa6041c1d5801524ea09a423e81be81130f942288509049e154c2c9856d0ad653b41d5801724ea022451784a308ee571a044c24f07ca154c2c9856f0a12118c988827d0ace0eac00c80150e0a13742b594ed020e15f4044869d0ab102261ad834b06220eac00c801724ea0cc430a82bb243a0dcc04485e70bae13b4565871d02e902261888aa90622113c1be87e30fce21ec3c080890e4e1a0453086f9265502265d08ba914022c3c0448b8686630c4416695c7051224340a985750c464cd43ef87e50fa621a42f4833108161714588433186622e044fc936d1711188e1888aa88aeb0c442f38c2b06ea)) (q (ReplayFast.packedGroup 6 0x22fc32e865906bd0356346808d811a4ada051c41b1e21008e0518ae5157e03541a78ab514f20d2c0118aa715c223ac03a876913b1035655f802315c24cbc4ec402381462b9426e840b157e4d243f088730fce205c3b583532db627640aa871d11d6052c56d80d50baa008c9218d2d2656030c2e193630ac24b543a98677080a1b2a0a5c4dd0816028c5728abf06a627640aa82ff159a23a4225814b0b221c542458de30c2a19444ad8a8f073a189c2048ade82972b344ac8add01462b9426e840b157e4d243ef929713b2055417f871d15c62a3c68d864714f2175c43c814b045a2ad41ad8baa82ab1374205812b0cc6276426780a315ca2afc9a487e110e61f9c3c083530e3a2b7c19883370d460b9c7a9889b01862ffa095cae3159a1374205815515b6256456e89d901462b9455f93490fce1f743c083530f42133c56f833105ce06449a1937b1ea6116c061840312ea04aa0aacabf01462b9447589d901ba175438e836f26921f1caae959308f21f9c3ef85810afe16f40618817085e4d8c3a887530f1210143228080814705cc54780a302aa1042051c4db15c22a3c1b389d909c22afc475932f166629e4051816482e7136c55f82ff259505560bf8a8f11d216144e340a38bae2afc107836f15c61c9c05182d302e600b455484bd10ca2a3c1a582ff0cde4a5c04092b110f20ca41168bab1569028e2eb80db157e083c1b78ae30e4e23ac68d8aa30f064fa42c5847903b61f9c3ef809f0b4600cc94b8879045e02141fe875102aa028c08641738bae036c393867d0afe1e0c2c584790fbe00cc94b887900b6325c9eb40aba23a19d489040a78a4a16cc35840a588fa0b4204cc5c51821019eb8a806680d70e3c671406784a209e4035809924ce02ac023824d2d12449c8a19111210a019ca84840b0f1e1e4c3d2885f04ea537c8804099a4ce02a40538d4d247a0264126912e80d7132c2a092670156029c05480a50f3a025c0b9812702c239841f1878f0f4a5124884907f222a4ae413a832121ee284436382c704f2025c010850108ae114410c86d10db601ac17940a58486132c933956f047a14040f380ab0136093413a83110a12594484094492212444c82191070ac601944a0878f0f4a1ce43cd908b014a4ae41dc898704fe0c9c4584509873622a483f9113211a2ccc19082610f4a1e3c3de4501849a0a9c96944cba4ce353405380a909960266023809889970934280857d222e1584265848303360f02265c57d099514061ee850128420e8c0b084d3024e0f8c8994501a4ce1e3405380a902e5026646783e709a605cc04c44ed88fe049a265c47d0d2e51b40bd44a784ea5942215c0db041e1cacb678aa90fbe15f494b842b04a912862eb87650ed64a5c43682870bda08b43ea449186ea175c23b820f15622b2c5648ac30d4a1c6c2e28647036511de2eb80db119a03e43b5886d005a17b43918c4688d74bac32c959488c7095c442445584fa24aca72443d96da590c4b14435816254cc13e441993a2113c68d8a5b10962aaa208c07b09210146028814f028a2a32028c419029e0bfc028804d047a10d420884811bf24a4c361441185fe053c0268051083208f421a8015087a112c24084cf082222aa21ec145029e0134028804905fe106411e8435139e29bc5438a9708a61204b5188ab07ea23642be8908886b16442408696883305140a78a8e882f199c0ba4413808a00f47be416f8632328a01fc16f007d103e11e8456873b083c1ce43eb8c4a23ec27943cda7f605821e1c23d08a10eeea248efe873b1c84ba08842805f2374017893b07960e7422443aba9da4c3a1d0d2310b6e2eb21cfc47d06f10df6b9b88ff08d64cb2049c08b01250de6168837395ce1a5c4b14345937a1faa1a0c8770a220f02192c06f07750c3e0c181dd021e011c50f422787262fc2100c67d0f7d07362a586792872200a0e1c0450825024e4da88f0811b023404989ae80f7172c2e480b900f61b9c0ee86df0dc213bc6c1407b8dce1b7c36a86e1038601ec5f98201039a0954b1685730c15073610081cd0dce1b840e1807b03ba1b7c36a956f12ee58b46d1865d0c1508060e686e70dc2070c03d8a8c8387073427086e703ba1b7c36a86e10b761a4c38b8f6106f2070c2a782450b9e14d4b16831114225a3c5e241cd8dc20734349824512cd07362e581cd0b920c3a0e6c5cb039a2fcc0af86e703ba1b842e49305048605ec97d8456839b1b9c370807b0387164434940b9839a070c270823d02fe02e437381dd0dba1b8413c8a6103363d740e9c0c5147d073605c86e703ba1b743708324838702e437381dd0dba1b8419286e70172077436e86e1019e05ea0dfc0f50a422cf205cc0b9037e1b9c370807a837f164405cc6df0daa1c0c2a785930dce07743708d51017105963b48dae82c305940b08ee10e8a06fc887957b225906fe0df8745038644fc13c8f5f0836449426d947283870e640b08ee10b76106489695f5224a02b4b8a881f073d06fe01081611dc21d148968c3f2af6115c229913d221e08f429f913f02ca57d420c8047224a10d405697151a06071c0e7882503520f34093868911ba23940b680ff194105960b08ee1225a1d14abd923482c305940b0913d037e48e472041bf9c82058489e83e5225905960e1823d225a058489e81c3048a411400c910f2a12) (q (ReplayFast.packedGroup 6 0x14c0904077815e01dc09c412180421374013802507d6160c12781c909ae237447281211a363e3c20a8735085d04860b096ad295901ce0fb81fd00e604e40298120804f09440b184dd08fa160c0138afd0a5e160c01185c528924682013c1dd08fa009c1da82450a5e058c26e83eb0b0611b44be84f313c911b60ee847d076a058c1f585830afa11dc57f81df00450ed61f58551095a0fbc083856908da0ed2256c56d077a164a23bc6152dae12b426e8af31ac6077e2e28952804f058c26e847d004e02ec1f585830afa0944297847707de0eb40ef8ae913c23d9432941df8a4a276c2ea928d03be557a292c76d15da14942c8c5c5004514968d094451e2d11de2c1857d159e2b543b689d682c7018c23e802703ba0fac2c1824f0aa214bc1288245025618b40b1852b1b060d54363865682c7160c013847d02c6154412783eb03ba018c122812b04a214bc05d857d08ee3a5427cc8a30cad11de18889d1089e10f623b8d1a82c709b4013412b8e1638443254063849e11f4727402788fa14bc01385830045009e13e80271f1e133ca994027804e07741f58583049e15442be80630b2608f4122827d02561c2c708921d1ed22a1c21e8b53295904ae0958f8f157616dc66f412ba95a31ea031c25107d6160c2b6890707de4fec6fc8c7a804f0fac12881dd004a154401385250ada38fcb4889a2804f09441f58583049e15442be8593047a0fbc1de84f904fa0eb42a68ad125a5009609582510b220fac0b184db075613740958025004e00542a88569265a14bc122810700c6160c1278d83243a0a5c1dc847d099e1b1c3228acc82c70fac0b1873507d6058c1d5812b004e154429782450b26041c031858304a2093c2da93fb1b06487414b83b9011211f433084d70d8d19867778687209916d6031858302560fac9538d8282c70094013855107d653b4122810700c6160c127863d02c6232c35782af0c95058e2c180630c7a0fac3428551048a041c013824f150e487490481628b2311f41f743dba7f60a9e2398bd680c704ac127825108fa0fbc03185b482570fac2c1824f0aa215b41ed85930a5e19841de859102c20a9ca56824f07d60f6c2978591054e160c095459187d615442b686610b06093c01387ff048a14dc304921d0b211a0e3248826854f0a9c05696ac8cc30fac00e896d09f214bc1ed83ad0b06093c2be854d0b6b442c8988ce507363d7405682a68a9b0bf44e885d51a5a204c432854d0bda1cac56445918c5a2a1a23cc36504f90fae1f5863708f2160c2be955909eb175c53744f39e2a41bc8f585c32b610fae2c1859109ea2b542c385910a5e160c2a883eb1be64d4c01081eb0dca09d4135863706d6352495f84f308fa23ec8e88f8f15990fae26e83eb0b2211421f5c021049e1544372863707d610dc1b544f58d1e18dc29785830cc216d427a8df326a607ac9c7827d01762a2c52c86a1151113d6330852d08f2093c2c385910d06160c2a884f509ba296454d8a8b0bba29ba27ac1dd218213d2330c1dd0cc111e631b8583139d0cbe06d88c908f20cbc3ef468f8b22160c56a41e38bb6078a2c1c251049e160a345c0370e751a1e6db8bbf1262454a337c6490cb1199e15e870a8cbb1c9434092e909fd19665bc94f729e9195e47794491dd22efc823465395d2153457d464daa8a1e5c3ac8bbf26c64142325d21d150d15362ea854c892327441df8491089d19168af929b1bf9153639185ec81cf11f4073415782ae11c476f413b8a9a04ea005c219001516362c68e6e833305040cc419d90b2318c51f8c31169231449b9819d036a34ea19cc3390d5118ee15a88f2892b093424a4633a33e415411a8ef68aa72af419a8ab287b7154c1ed96c6821f050408746258e5e2e9c49646238b8a1eac560460ba9024adc51c430f82820854971830e88c3151c23095448c0b1a3c6948d908c0308f45f944c1821a1f5a0c8c191018a508ca7f877b0dd620cc26045e789424e122f2c4a121a104fe010813f02820d9410a808b17e24b8c38645dd81b608249a483530b671f9c215876b278116c610480c508ed0cbe94b8b39050902d600e840d01690a8e3de9509284a402a084c109065d09a629682a304d1169e0c786a5038116767d5841f2361162e2b1856120d1161633e91148af715ec128857508e211fc8fc8c59054115eea2491b68aeb151cb4542ab982a0aaa1c3c3470af60e1a2b8c6a50b3915be7e8935a89f3093c27c456781721ba212cd2b7249609622acd3492b7620e22a1c879275e0a1229fc53f09ba025c617453f804214d418b93008a6b13745e7450981ae17742f744598bae1ecc43492b108c659ba1aac35b052e0e44b178459009a26bc1aa88f48a0314946ac44e78cea2a92265c26b05a1085e010821689534f449a5448ba3e6474c1f68fa088d711ac17d445b8eae2a5411f443d82c259045d98909087910be2968d910b6510462eb955885970b2c7b84409a80217940b044058d0a0eaa1f6c41d09cd092618b824882fb05740be422f92e208ba10fc571043d0ee63728dd285270114149402b80560fb21afc31309510cde57585368663376422b42f9802e30a20bdc69702f50676062819c845f0c4c60c41e78aa22e3a0b9c17303b709d413c917c82e73dcc13b8fac82cb25bc466886501764a5c9bf827c82ab3ec4b47414b85f2) (ReplayFast.packedGroup 6 0x175c3918416833b05a423a900482d306740d3825702d2452c19081e103c60c5485f41e3913a0acc8858679233907863f5879510c618740d487eb0f2a1f4419086bd06d6235419090bf066a51d415982d3060e442a0e4c24d1ded069e95a919a833b0fe43f54169817616ec6b94163813e188c22e413b952e2964537884b139d04e60b095bd081219dc2ce412b8a8256943c54121853a1abcb4e897a820f05e41288697028201f426d84570336067206eca1d018a2cb459b40b5840e115a057d26108ae114c1ef8d5280a70754afe403597623c4a015d04b1e8e41c47dd906d2a1641ca002c473015e093c2a883eb00a6009401a802b03ba07845eb84a3094a1bfc383870f03ea07b40fe8169000a114c4d081e3081a54cc6a282f3058d02be02983eb049e160c12295cb150e02d2029c053004a00d41f2823d0056160c12883eb03c2091412786150afa02bc18880dd038a25f4083863d0242039c09d84bd28321be48208659276504860908037288a1934345905c82434c7ca248ee91de63acc9d983010d71041e02983eb0b06236406ec0af004a00d41f2823d0056160c128855107d6091412784db01ba041c073813b024219047088e3f0c062b12090cbab2832228c820410781ba009426d8035015e0f9411e802b03ba160c128855107d60914127812b175613e206ec025099e136c01a844b0b0602bc18883eb016a346c52d82fd077e274406e85d5192651242168af8816b00d4a24802507ca0944122824f01ce1a2c82140af89ba014c01a823d0056160c12883eb049e15f40e2872b12fa29f41b68b3901131cac06d85e680a70fac122802503c2094401a823d07ca0224b0e80370eea014a044d4491df5014e01b95092a8a46ba01ac47d049e00d41f5852f0aa215a4083802b03ba009412881e1048a079c1d5805317561984363807789ba115a029c55107d615a401581dd020e079c127803502c2160c2be89d1089e242455584dd14b616c468d4035806a0fac2c18d8300a613741f585510b2615ac0158583048a093c17b8a610512136c1d58bab00c7154c56c403580a613741f5852f0aa2164c2b5802b0b060944122824f01ce018c17b84db0756199c5d58127114600d4230910280c7160c1f586150afa2af456b8aa12cea19ba029c3eb0aa2041c01581dd0b0600940f083da80570fac01281e10aa209142c1824f0c2a0ee401580530522041c2c985690d0a018c90e856b0e6a13c434e807727f612cc1ad808880ef0d2c0b08aab25ba2b2c95e836514b501ce2e28aca80a7093c1f5824500a6572c01585830c2a15f41eb80731a3601dc55f8c770cde303203bc58300e60d2c9b98abe80e700ac2c183d7049e0fac12280532b9615f403989d500ee2aac543863d03be2b2a03bc02b07d6160c127824500a6572c30a857d158e2b2454f86490cb901ce015858307ae093c1f5824500a6572c1a586150afa1cac99a8aa90fc61f9443d88690bd217b42e286f9089e1a043728ba880a700ac1a583eb0b0615f402981c507ae2aa453e4053804a00ac22983eb0aa20ee4039802507ca00ac1a5858304a20784122824f00420f5c03b92dd152e2aac16282f705ea487438781fd089202d4472827500a501de0158583158e0fac2a883b9048a093c30a857d00ee59e42eb8b9080ef19fc32186470c920bdc601407380560d2c1f58583049e15f40b081c52aaa1f94434802d14f900ae240802a80c70fac202402b8056009403185050009018e010855107d600ac01281e1020e0a9a015c47d004200ac1f580630c0e1b94987406387d600945108e110a060eac01285510896162419b402b87d615441dc858304ee09d401582d308e6008c03194490a464034125900680c75124a3d852280570d9c1ad836507d6160c2be8121004a00841b3835b0056112c13a82770b060fac127855100463d6c2818519085e1c0c8a4402b87d615441dc8583048a093c30a8107243a360c56c8ab30ae22af2012c06308fa160c01285510da20fac36d88cb04a20fbc1d6802b235618f426d88d88057008412883eb048a160c127857d2b960ed42a6402584a200840124027821a1ed41434025805601dc01383eb0aa20ee401282450b06093c09582c504ea28d461c83eb0aa2009c015824f0b060914095835b015e01cc2be81218922346a057c3eb0aa2009c015807700e60484162858307d6093c2a882452b961f0c1dc80250afa09d40e481f503ee058c37683ad0a9900ae013826b0afa18542c183eb00e6093c2a88245015e572c0138121027201dc012834903ea18b41bf802b27b60d6c0d3437f83ea07dc376855107d608f42648604869315f430a858307d601cc1278551048a02bcae5802702420b1409c80770772009413a81c9946a23745d18163078a1274656416393c60fba09cc8d111c223e434188da82430ee4320826b06d611a40fa8348815f009c135807307d615441dc85830c2a02bc5358aff1592246c3f08873118e2bdc6938571157102be013824f07d615441dc834b048a160c30a857d0e4602bc340887f0fd20dfc56583e90b8a2afa057c64305ee1d9a03bc02707d615441278291048a0ee4083921d00e6160c1888d8307d6160c30a857d15ae2af43378aa080e7009c1f5807306ca0eaa039c25108fa009c13a802107de08f401383eb0aa20ee4012807300ee))))) (q (q (q (ReplayFast.packedGroup 6 0xb241b9431388fe383a048c0910432022c54942fdaa924fb42714269818a2f2a124c6c52d4106f6a24819d1e6e06f47d087eb0c623e642388f7c837b11f47be40f38e62159a06ec20f01b616cc1c140d78d8e2eac11c80210db1022606b82fd01121384596408981e606a406b82fd1b0628745d782ff180e0374395967704d20484044824881e7035c1b38bae81af360c50e82fd123a092406d80d7165a4d243f3876b06a60bfc60380dd037a03cc091830780fa060a124cb7d1735035e17e8d83060e360c17f8215028205f40108baf01ae0f4412440d789ba270406b831285fb0bf45c54313943a084405d93e285fb360c2eb82fd0a7e0c4c2708c2d143a08446188c010c9229ec48e869f0cfa5562189ca1d0422175c26c891d1d92301a17ecd83143a2ebc59b82fd181e0d6c189891d27ce301a17eca7b1b0628746008c310c921c8c2eb82fd166e063c0e086a518662ebc17f96968383036c05f81c10f6e0b6c43c4313986200845d78723143a0bfc09092ff166e2e2c0bf863d062505fe2dd890302fd0c4e5c5898106ee0c4a090c0210302048496b4313a7022702183c2ff09ba043c9b889c085fb08241078b3685e715842b1905085d7542411187bd007a3e0a16ac44d25ed0af62a58344854f152c2ba42a5863a11fc0c1825117d50a4618b8365021d09ce0c7810c84d3303c60e830117f5081e872802883f70d8c41f41e78b96597a0f1c3190919065e04e819683c3161c34b41cd9242195400294128393091cae141af80ae509a0cec47f0005032e2cd867081433c5c7048eea80a709a46c282ae804b0e048b4400380a60094001908f04da00347c788d32336104c135914b2342120450d91a280a70094001908f04da00347c788d3233654cc25c826b1efa452c07e9004804b00348d08003211e09b47be93130f2e1d843c7881b04d600948cf8053231e54cc7b484b9033a032c0d780a1267e234c28a846523350676001908f04da09ac029918f05d20c840ce8025233e00348d08f7d2626178c2f081cd10b640148a587950fb61e3c3cd835703c2442c197824d03910786001908f04da3df400691a1004a467c20384812345073600691a10006423c1368f7d26261e543ed826b06b2452a0e4c2410c650676001908f04d6014c8c78f692a66028426b840a8143000c847826b229600348d086c523461af413681a910b6401415e917480a700348d08003211e09b47be93130f26217c3cb876104d6452c2cc80a124b25c648d18481200900961288ef7004a468c122937720a90036001826f211d000e00191a1001a09dc8a5400d8006468404e800d2346014c35e819d233e07ec94e87bc833b014c006819d0d7a468c1288ef7253a200a0cec0032342198c30040538006468402982791ef9014e00691a30a96000c8d0809d2216376c01e809f2e4e1e3c3cb87950f4a1d8443187d100a64b2495c92cd0a2a167c2d1819d03f6186c38e81b30bd621b44328811252e10840668e1706a621e416e8304833b00348d197270f1e1e9402992b9231e000c4d491a080a700348d18003234202748858323217e08f4029866303f605a648394e480a70c84b9387950fa2218c1a5809d180a0aac1698305069e1872006c003234200347be80530dc200148cf87bd0f1e1e942d28467231d014e0068005233e1ef43cb877706960c8419190bf2b1a401442d81292009003600182792341000e029800d033a452c0b48003234600148cf87bd0f1e1e9495c8d03231d000e2cd85470d8a07243d282610006026c11587950fb60d640d4935883931e3c4a0416980a6151c0b4419d80a6151c13a81699efa104ca8d400d80a6166c2a39005008208ac3c787a504c20034a254053864205a47be81c9039a014c0ce81e1233651b444e41e1a3464ad4802419d839a468c029910b03920c842a38ddb022a07849e7947505620ae49d385f122960ca43628941154a06743c741e1839204540b48f7d009a07348d1805322160c840f095950be20a940688e2b02be12a443b8245233d07868d189410f2a218c15c914b0d8a442c8d189332339069e33c830880a707240b48f7d0642069c08a82b500a60c4c9e741a7a00a07348d181c902d20c840d3919b113a51d415995d4834f1fac3ca88631efa534c0d341cd83920c84ac69005008200148cf96fd0f2e1ddc2399251233507260b48f7d217e0c8c0d3c275229506762e881cc82d305a48d18481039205a48d193130f2e1ddc01e83210a8e40140ce9271217e127c07fc0ff0cf506760e481692346067488593130f2e40143728759064206a41b582bb217e07840d390be83c30b4c16a9055292e090c8c182731ded069e12581a6839302ec231419d82d2468c120819c834f11cc8cd419d800a467c82a8965039105a61908169200a067485f81a7056a4f3c16982eb20aa093477b94cb0f1e1e6ca94824f233d069e0ce90bf02d2401401e83210a8e376c885822b25521e5443181a722960ca436285d70c3a073633486730cee05d20d3d10b022a0ae40eb82af279e17c430681a7269605448ce81cd1ded069e122910b10ee467a0cec169200a027c01e83210b36151c0c9832d0bf208ac954914b0f1e1e643dc81a7221606749d3919b0f0a1e9c4b988b70aba01541fd9054834f075c2a3822b0f2a218c6ed82bf06d6467435e877f0c36) (ReplayFast.packedGroup 6 0x5462708151178a050410a8217179e28245e9871f03b2050421780d31772056c214807d0a1105465e78bc5036e06641a584e117a6135c5e396231799053e1b3813f827e18bc04e890b174e32a209fc62f0c4a003411e8271068a038410c8017129235440f0884f06f6094430585ab06b9045e395822882171da427f410786b60dca079c3390c7502e618b813e8163027413e40a7861a0d52045c1d502ed01ee2bd8f2880d3005c4554043801a010a024c51d014d00e62a3931307124cfa013cf0320c22efc8dd402586ea0b7416f8026803f148407a831f037d006e13b82c9002f003401c857d003e027411e827704de005c4c58d51039a504c39987bb0c9e194400d8bc516de282c8ff8548802f00e411e801704ee258c137857d0b762f145b78a0b004a06e201fc219075a061201cc23d04ee00341378017003e027418a869712c600965b78a0b00721c8c0bf84df1631007e3708fd3001a155404e8c0504661b4c11e9473120e592400f8025077a520454680e1044e1122012c23f003a1084546401f813a00346028fd30466248200bc00d003e009400b82ad0a4e027401f821908b5007e006801f007f009400b82ad2c3e184404e860d28262a1c04e8c0504ee03ca00fc025002e0ab4306851f0a5a149cb0f82a924e60274202800d047a504c10c94e50c1609540c0851f04de09dc1c34017807e0914006803f003e009404e85df047a005cb6e801f1b1208747e6403f802e08f4b6e8115013a045c01f83bd1f9900fe04e800d2eae535a012c23d013a0034012825915190096121800d013a0094ae5804900d2301403d803f0dfe0bec9a58167022e09549e984991da101ee0348c05013a003401281eb03da07bc17d870704aa07fc157826f04ee0d1a01fc09d001a009412a809d00d2301402495cb001a126403d8117007e3b4203dc499001a141c228809d0092572c17d84dd099e3f347c480b102a20e4c5ad406989b60032024c00d013a009449086090dc24f62012c09d039a1802008c09d0171003604e810b002201ec11e8279180a09bc13b8457001a198c4c586970afa153c12894730092009421683d717b61ca42dd932509fd009620982fd1a5e0abc012404980f6042c04e800d0d2e153ca39824504ee262c1378c0504f2065c3e2814f080e0bf4155400d80f609e4008823d08ae09dc13789070216027422a817b0336065c04580490e120032024c07b021608f422b8277013a241c13c826f08aa05ec0cb819b0116012401f82430e6a0b2408a80690e1e1d3c17d8b3b034a5a7425f8b310885022e04e85bb020d01a603d809d047a115c483827904ee09bc22a810b02f6065c008800d801a051c9e9400d813a066c006806900de022c1cd844707ae2b646318b691d9101ee207807a829331549138d1080f7042c04e85c90b9601ec397845c80f7180411e810b013a16ec0cd807b020f09541168a3f10b252c45cd407b847a0274085827702f60b44083807a8023103c2ab810b013a16ec11e801104ee0f5493a818302f62a5c4e7857d12a5042e3708337047a115c2aa826f000a027413c89072c921734a398fd304ee16a4239848101da0b1c08589290292074425293fa8217138c697843f099a0b940858e592c250cde23e8005013a378c11e83f9258a18dc13b845704de0bf48ff939482935b040a4953d2dc20cda0a4c4450ffe0f2c0a485ee83cb22540f28fd4877b001412a4373940a1aec1bf434391da049a09cc1390cea16120c8cbd516322f645e2819114150c7e10789f08453175c197400b8c7a002c13a831f09c25354304822905590c7e35783428017138418f800b29aa55b412085772a0d0c7e3178639013a0bfc36886db09aa11cc922831f04da4b041f58ecf0e1e16e494d83bd2749091e12391fa804300841b9409180420242029c02100a51196010897a811b0084046435580420d52053c021014d024e0108092805f00840174463804224ba113c021044d035601080d4886f008421b445d804213ba217c021183d10b601092fe8853008424b414980420522210c0210e0906060108180882f008429542f980420be220ac0211bdd101e010842884070084101440580422eda1fcc021172d0fbe0108d4481d7008407543eb80422e0a1f4c02124150f6e01089be87a3008469443b98042189a1c9c0210725006e010801a86f700841bd43b5804224521d6c02112210eae01088fc873f008447d438d80421ab21c0c02111c90dfe010853686fb218471d434384da0d0a1bcca6515da0cd455b437784ea43ea139c37104e50d261a4827086e70ef41be436da8923ba423e94491dd23bc423f85130fd618c454843638cea04aa1acc67d2a4d0d2600286d285cf5124001420b84160b9c2ac8353083a4dea1a2c09d00f507760ee823d0b7652c44eb41dd847a02740ee872b0e3a1c8c61986dd18610cde04e8254865b14ec019866a80c7018c530432383aa019a189c2d3292d076e0ed9101013a45f4191831319ca4542189c313066e144a191cf730646340c28983371c1d0c8e196915106460cb48a8833788fa45fc95a838c865b076c880809d22fa091c1cd41db8626144c196915103b6151417f837908e64c248b941db865a454418982ff22fa0cdc0ed8f73083645942d587ad06f10cde196839b22a10cb618982ff073d0c8e23f8512862b)) (q (ReplayFast.packedGroup 6 0x2d2c0458c53060e4d6a085cb9d1866290417f87830fce1dac0748c6509ba2d2c1cb8c5281d70c34ae540e995b22904074807d129a2e72074c0e905fe1f3a074d3750e522904108899b18664dcc1a586c702162e72005c1570da21b6c370862f02e21204239863d0c7218a423e84e101d203ac1bf83e90ffe229c5ea8f8f24ce002c12a41718aa2232a0abc15708fa0b9a0abc4db02ae114c2188457000a09346cf415789c21b940ab86e1260e09f4b8a83bc82af1b6c368857302ae1dcc37286e10c72136c23e84e125b6115c229824507ea5c5413e415d960259dc5b541578866594c2688452823f158429d94ab276e1e3a08cc4e12e410446a24900a82070e342dc837e81ff17145fa40f3815a32ccb7593ed09ae073c3c39285162a209429683810561027e23e82ce812704440c140698eee1d64000808480cf2f248244065ae46585a030cf3918fe40c202fc01f26ea0f5a01ec01104a20062008c0e7003203cc0089113051e444403481a900ce3d6401e8093024e06d40d890f704d641fc2cd805f013e42c408193130f1e1e5c3fc876101fe44247ad952f080601847318065165103fe1299107071615843c485f91841027e073801901e6004488980690352019c7ac8093024e06d487b826b20fe166c02f809f25920c84886811f28ea184c07f8253098633da07fc0e7003203cc008911300d206a40338f5900be44340498127036a43dc135907f0b36027c964832126261e5c3b0878f0ff21e6ca3a82d3036200f48848f5b2a5e100c03089871651027e3d2878f0fd6308202fc0e700320a3c0798011222601a40d480671eb2024c09381b5035606c4888810500bd018604f878f0f2e1e943fc876104be100c06485d907fe21e202fc38f21ee09ac83f859b007a365c12192652086096c3c785630f125d942fe805f00c21302049c0e7003203cc03481a900ce3d6407f826b20fe024c23a910c81270044889911101260a3c932878f1322120488a40938ac6024a07fc28f0022444c0338f5921ee49943ca8863090211d488a925f221901a60738019051e01a47ac832300ce049c0e781c70d1203fc217406981ce006407980bb002201a40ab827d03ae00f405d8011222204642058253220e158424d8139890204e20abc16100220a3c888811904a648c44699107084e44342b084890ec60eca08cd11307da4422034c01122265c5c404880102c202ec03483e1220e04640ab8473221a2554049415782c2444488a8697289e19d4265847913e62cfc437840a823344442b081610766100c24384892212443426184732a9e445434b82cd289d01a60b0803d0022444c03490f704d641fc228842702ae254408c41578176444c8848f5b08061d74a2e411988a2109c12991072b06024e121904280d302ec008911322220d2cac8827d0f1e1ce43fc95312212094c91888d3220e109c886856119dd0046888800d04f209bc7ac907f007a027c11e827721ee56443c787970f4a1ce43b08069019a004426e801701260b44ba2859504c20c843634093801a024c530406984f23d640069111036a049c12183c300d2410c21393d30ac6015403783b7220d03ce00180e78032039c12880f308fa44ca079d12f02c219d4238912b057a13b2073c01908fe134a00cd4491dae0064772823d2dba09e40738e888033512476b80f31d12058400c8ee30a8e11f4773867504ea09241b640f380323b8c2a38edd28923b5c989878f0f221fe439e847d1dce03cc0b08edb0cea54c4a9383d91db1039e073815680333b74a2480191dad03cea248ed71dba030476c93130f221cf42a38ee7098e0582059c41d124502462018ef48117136c240811108fe051c04580b3013a137407987330a06093c6fc8e1f099e02444ee40f3828e05e426e811106d605c408c83f70696086468a815d0b5e03cc9038190823311fc0bc8111028e022c0598171013a086426e8f8f0a06120408c87070e121b5c19d839308a1046626d847f016604440a3808b013a10040bc81871f1e140c03484c51f2613741b5826b08a2060408c824f01e6072423192070cea505c4ee80c516910466088809d08fe051c04580b31f1e11440bc84dd06d601a412093c9043e05fc65a8e55023106062ed85b882f311fc08880b3028e022c0b8821909ba05e426d8e2282f3027440a8dfd074209f20aeccdf175a5d2c1024111812602ce0a38bd48127086403480b3030a0574049845109020464a0986970c9e1d2c206837a816711fc26d80930a060864034924b0222051c00b825908a213740448e2301663d6c6ca83f7086609ac1b583331a4e0642059cd03094d024e0a3806909ba5ae412c8017267a11fc0448e2317aa0ddcb56409183a62d22034c14708fe0864048871102f209443ce83930902502c0498451033601a4628409182f207dc04880b303021e7426e8147002e09f426d836a82ff1c0468a843b08a105ee6158151112e008a0b3c167171905de06d817682cf175c51580db186e1ca4108898502f613fc7ea955902ce3f3a0bdca2b129a30da0bbc18f0316150a0b3c83b0a764a5c3e992b110f2158c02d815b8b36027c019808507fa1d443aa87a50f121d7c1468ac082a32a2c0a8815b02ce2f3a0adc4cf02b5054626e815082cf13ec5e3415b89b62f1c5048bd305da2f1c5e68bd30d46282429a84bb16d9) (q (ReplayFast.packedGroup 6 0xb44012402993aa00b44f28029139600c419e802313c201d442387e90102220c063805105fe04ec20c814b13a5020601889e10052272c19e90cd1399014601689e50052272c018833d0046278403a883d252220ec419800d00a2277c09f862f03f60d2c4e986b3192900c626d803080a31354018c9e5005b273401489cb13aa0d4c2c893548053009401484e113c900a626e89e113aa00a40a6863711060bfca7740298046171438e814d09ba00b444f85c513aa27841eb802d2c42211c014834f0fd218544e98dff052e274493d402d93c20f5c03a402582a2014401284db0102258c399802d011a2a6a016c08112c600b401880d500a20094399808dab460382040c08d0cc600b401880e301aa1c9c016805106de00c401284db012e2f848ba840b12b2133c99b8bdf17c61f7c2ea86a3073a4cac3328080812f00b40288031004a4db404b8b1f12b22c72071c0510062009426d8a9b17de04bc4ac8bed10de2fa2046c663005a0144018802509b6023454d8b27025e246c3f38be90ed603149c28b7a81ab2964061d36d0045023601286470e4e00b4018820f06de136c046840b0b8a133c0aa8b210d4606cc2eb86c8812f00b40288031004a21bc1808c5b1625023601893490fce1f743c0936d12ae1f7c1a986470e4e083c1b78025099e05549458be30b86030c351839d2cb63d4c0408617020a17449984051804a136c0458031004a137458c936d17a900c60b68024805b1374012c02500a2084c0a84025804a00c44f489f70bae138450c802d00a100c60a88051041a00949b08a190062273c9b9888306960d3417f9641140e1abc4fb8a0b001e14f404b8145026a0d1c11c82631cd100c6012805126c228649b8813e805b3b245064025806213840a8805100621ca4997888306960bfc012802d1782057469d81e514de1abc03e81230f5e0d1c007845704da06f2016c08d12c600c435e815100a203140168b70811b00c40a88051006704fc1a5932e805b084439493151782023499788831076210493e802d069a0c0494b886901a900c60a8805100624d845bd884b17d100c60128033006100960a8805104221ca4580894b2d9e00943c1403380a2084410a814100660bfc1e3899916de043c4cb8943242100c6018803382a2220c028403189ea00c40a8932f00a100c6028821100622dec7648b70806301441088024805b175c41d8841108e4a5c90a88690fd221e43a6802d0bd60cb41c2402580ea20ec94b927d0bae4c9caaf87291782253495888790066058c19383290062009433683090f9a54a206ac7290bae00b490885810cda00c42cb85c710ba1e943cd80d504c2001c06f89b3050d0356142828301c608da046c57f0ba65582028cbdb142a0544107872b17ca01441c187e510d202345fa896f16ed02360a88a15041e1cac02883830fce2f940468369127e2c8a046c1510e562f9407f82ff142a2a5c1878b7712d22c8a028ca1502a2083c07f82ff0696035409f8bb3152e14f4187800f16ee356c0288097011a4b3c11c890481ab0d2c72980ff05fe0c3c54b4097801e025c0af835f08d6504437f870f04aa15f42c78aa90696035205fc6a5031e0dc405f82df05b20434aff40bf8d4a0dc405f81710fb20b5c9e540ff96ee05e450a81510f061f9443487df0fa64a5c3f3876b026625842eb874d27d200b443c938504ae14ec2b1805b017602c40ad8a1501fe03141b48b2282f328540a887830fca21a4395942d16ed05de1cd91ae826704cc5bb85d7142a054410784bd0afa1e0c3ef9297095621e20b8c2090b4d05b626d8a19141a054426e89e9099e082c509412f89b6316c5da410f82a2083c06d872b0bae115c18e817102da5b44b379389025e0d2c43680bb24fa043c5939383164505c65f28be926c2252c285840b18162eea0b6c0db01fe0a94001841f1fa904de6a694d502da07c2046c08d25ad04a67428ea5083a3aba013c54104461e5c3ac8ccf1792309c7a2841d004d019e1b681db0d16019a088c1bd204e339400140258bae036c1ba8025038103ee52d83110bae274406d837505fe17745648a9f11c6044432481e9031a06cc90a87b30b7a03e407d80c302ed04462eb89d106ea2b2454f8649038102ce5658aaf15fd0106099804101660f9c09640b3816619e433e9449236902ce7668677289246c2020c133047a02cc0208ecd2c52126cb4385330a22090c3ca8be720ed010605983dd022240bc8fe80410c1e17dc39b4111848627241e040b381660a84099834102220f9c0599024822302cc0889487048604dc7db40b38266010411e82a701660f9c1ee817104561e5c3ca8777105e218c09484b723e2123c9b0861c82e3247c1f182430b1502ce020869712c60b3416882a7045651243c787970ff21ddc4179251096a121c0b891b3234e553c25c8d7104ea46540598f8282e30104b4383e30486417a099c07d007b512401e401180224864986812682174624ac1905a81af0b9c00b809d04ee0e640ce80a481070a1c43c808281274f2c0dd82892bad022e52080e918ca2b6426e821918661cac085808b17ba04cc049846501ae055e21b969c81272b640748c650216024a06bcb9d0d8e0372045c0e918ca2b64619808b02161cac26e8a4101122f745ce80dd0696035a045cc3314821e0c3f3876b021603a46328ad909ba) (ReplayFast.packedGroup 6 0xb4c12580930272469a008c00b27a601bc1d18243049a094403e82eb0f1e1ce40208451084e00f4a24801080830104005404b809611fc005404b849a01f4025803d04a20034b4482250f1e1ce4121944900060f8422984270021012e0058457008351240ce400b849a002a007d1af0cfa46ca005c2510016010423e800b001e094415187970fea002c11e96890096136c03e803d0486007424982e707c2008caa882a30f1e1e6c06180b30cfa46cc8c4905b130e0c0403940b3a30e46bc82c85c5130e0b4c05940c385461e543e8878f0e7201f4008804500da0fdc014830b041e13aa025c2510016010423e82e708a6109c00583e104a20a8c3cb87f50f1e1ce411e968900fa00f412195510023004461d867d02150046022810a80170044025800b01860864a378da90a3e203a061c00b0022012c12894d72ade56d400e8ca328de36a429c851d0a3e0b44a7782252b8e0d6c188879507561f4438780c308a24a1c19240c385a6012c6d482d1069601f407384db025a024a008c00b0022030c03e803d04a2328c04440c3843224e204cc311077e02cc52d80990a2d025e2208531296228a2008c00b09ba0944651807d00220e44044803c8023524400882d1003a094400582a31946535c3ca87d109b601f404b82d30046030c2aa94730d8e49fc0ed84db018e19f48b140c389b609f417486c71029004600e824304a2002c15187970fea328c3ca87d100fa09dc1ad836509b6030c07580470021031e188809281870d2c26d84cf01860aec0088311008e0b4c17a82f702a6190c0498311018e28a42eb872306ea036c0458b370b4e303a063c72301ba00a2049c3050e560e0c3f387df0fc21e043b587d310e61d3452a8a25012627ca061cf890061011e05985170e3a1a9407d404585e60f02005c00b009636a4a3684572042002ca378539044a1e3c3cd804b1b5253bc168801f06ce0d6c1a580310a3e01f4073845704a2090c00e8045054a030a022c04b29ae55bc3c682b105a6197cb0991bd130e41ba005c00d04a201141b381e705a213840058047048609b4a4894d52dd6048404b83d12821002e22b8003001a09f4005804307350116063804504ea51b4136830f00a2011c128926729aa5bac0548609001a138cae7940305ca1ad4117404584a20a8c3cb87f508ae00340018045073656a436040c788ae000c1eb801d018e02ec1cd808b0bae23347648a3c818f094415187970eee031c06982d0818f094415187970eee0d9424980c701a7115c0de8003008a0034239839b19ca035c92884e8818f283c22b8003001a37e41cd40c380a6066c03e848f07061f9c93e876b0e9a038205cc25102dd01d682e9047207a417c450903a806745bc73483ef1469007600e8a75003a02e45c5401d80ea009400e803301b2225c5cc403380ea00740198a8080eb01d406184dd14ad030e03a802909b606a4061407589b6009444b84dd160e022c012889713fa009444b936d172900ce0998074803b031c27b800d0066198c4fe801d160e4d8407481230c5e07ec508932e803b00cc06384e1003a302c53b40938d4a024a063c0c700662e52063c0c7006627f2063c0d326da031c5868025063204ea063c033018e137406180d309ba4db410785c50066031c26780d516161b249bd40d781ae479a069c0330116031e26d8b988067078c012401d80ea00740198b9301a62c4407a834b018e009207ac03317264cbc50140d394060d34997403380ea034c07a801d0d4a05040198b0506a24f1453a8025107620f418e87d3252221cc049c0930c2a4b0a0a0c0f5003a1a944f5814481a70074352814113f6034c1a78145ac4227fa0a0c211003a1a9403a84f70066059cb10834b16da031e18c846e80670d3c997401d803a031c03a80331709031e00e84db170a04cc06c8024803b031c00e8b88818f2e040198b8513f2009418c80c7160604ee1b2846e8067136c5c4803309ba2c0a019c9f916fe4db45c0401d96fe27e426d80331709005600a801d04c6201a099ca7502661384587802511060bfc227814b106a2e1a099c4e114ae29bc396836709aa18f453f933911061df417f8a71029629ca06cc0d900ea0c5cb4a40d98c7a01d603a8a85011602e644b802480eb02e4069807513fd034e10989fa80eb02e403a88470fd2034c4f380b9269227ea069c0b9004a01d442387e9107a21cc2e2871f06ca27ec36689f901b200a410a814105220d840be805101a6088206cc9fb05fe0e1205cc0d901722a0c0998a750266084401185c503be220c33b82068267036405cc0b90049036606c8b070d7a2c1452b88970d924cba06cc0c726c205ea063c71f018e4f9401b80d9018a07941089383107a20342e28207084a263c3fb875b0109030e54280c314ad048e5cd814f01150416082824f024611fc0074123820a048c13a834b07ca15f40128365037a00a409980c5004504d68398f19177e47ca099c3111812297a097cac914d62bfc19a8ab88247093c002847f005904160028104821f1714045410588fe09441278183005a03fe0188289004a53bc1ad836700c5038e20a818280a7311439587291885004e13e8013002a014c11f4097812e00b2070c07514a1035618d84930c69031e108856e812f5b0c028408d85920092040cf8d2b921efa028c2c7004900c61668024805b)))) (q (q (ReplayFast.packedGroup 6 0xe5433a863108e244da01cc04500260074021847106ca0d9c1ad8013020a0acc005825505e20a6c1d482ef05a60ae40c1831105760a9c11287950fa208b41a58289074a0e9c101803d0092112c01c8302809314041f940458026010c2388013020a0aec159869706ce1cd4005825506ca0bbc17883a5074e080c01e84e303460122021c2b300160ae40c1836506ce0d6c14480628083175c0414039a66a1f7c6d68378805b002c51f842b1861004e0128013062e0904186824f007200b426e83d68073004c127830d04820c5c188802d8026027400582b505260adc29987950fb6218c17f801d06ea00e42429475064200b4005829306da144c23088ee805b00b402086c5110e0d5c2eb86a72ce617d42f983ce80835124005900d236603dc1dd402da892002c780868b20bd004e0128013029a00e4016800505461e5c3ac800b077a004c13d8043008a0a6411c8041085e01fc006404580160a4ca4b83f101120064a249363220d010e01c802d000a05ba020c00b0072004c13d802d077a0bc431f82ef0756080c0688944802f046c0838f6e8027009402080130f4600e40678016803f4d8ca0c9050802f005c2be804100261e8c00e800b0622007c021804b017609b413c8187044a1e3c3d28045064201bc26d843d13a1011626d831100725124022803b21ed012e021801f002e010400987a30072012c14f807304de09941318417011201b49438f5a80e7136c22a890704f9012e26d87a300720aac29394ed08aa08f417480451eb601b2022c0991a35010e00f804100261e8c00e800b001a061c112878f0f4a010c05d826d008a0c84025806f8032511483f92b90c324422025c00b13a22aac06d87290bc901160068187044a1e544318039055617c4a24841924fe444c44391148087086c006801f002e09142be804100261e8c00e8039001609f4022829f04ca098c20b804b079a0fbc8b7804300db061c112879310be1e54431839b222643dc3789114809727442088aaa808b1e8c08a803905563dbca7689892bce51241ef8002803f005c122804100261e8c08a801d0072002c331858d0b0e354400f834928261ccc1da896b0d1a0c84132954902ae06240f581f5023a4d6421a93f904461e3c3d280450032511483f91090b4a3d62022c00b0622008c02294450096070c748841b1e15012e0518e96808b002c9fc82230f2a1f443c787a506ea07e4014830b0612036c16d84590261007e02080130f46005c122801f008a055c2724045801a061c112879510c61e5c3ac8039027e198c00582ab114617c41b6861f209e1e7c8aa401f8082004c3d1800d030e08943ca8863002e161c01c813f0b1a198c13e811b1576041c15588a30be2205430f938c802f002c12a804100261e8c9ce82250f2e1d64a4b822d003a1a5c1f880890bae00640b0803701064a5c3ef941726c61e0c0558c3080270094009804100720a6c0028f7b0afa011426d81cd002e08f40b440178016096418884db003a005c59a801f017600ea00fc4db02b2007413e82572331005e0c382250f2a1f44169801d003e02ec02680172dd6594418186bf0051007e13e82e9003d011600280cf001a00147bd824505a6086c022804d0096228c49e80af05cd012e0068187044a1e543e8801717865bac0fe915f016a115c229858f073d01160068f7b04fa0ba400f88a3121624f417d81fd001a2ccc05a8f8e803f061c11287950fa20b4c40a8017873622a4b5381a722a9004e00984810081004e00582550476010408a801d0072007c12c8045002e57f4715855b0025011600582590622136c34b825505de0b4c01c8f7b008a02ec0268279007a02b401d804a808b3dec00582590622136c34b8255045a01142dd823d0d8e025a022c2390ab609f4101826707dd007e00e800d003e0114012855b0d2e002c12a82ef047208ec16980391ef60a6c10180e304ce09f405d80ad009600ec49e810280974e7411287950fa22b9c184965111510116006855b0016095411d8041022a00e402295fd002638aa022c21b001a156c005825505de08e4020803904060fbc43a8944808300e40168005004a011400583bd292e0fc40058183005a18f40d08040808b00e401680050c7a00e414b800b0306228c020c00b06da144ca4f81da8077002c59a803b02b100e601c82b9004900e601c82bb004900f617883aa807309d401c403b81b603e439184a0807300e4159802480735124020823d00160a4c144818704561e5c3bb8759007225fc042803d048a00ea01ec0011f6d00ee0058187052608ac3cb8759010a1e5443187770076000401e40418016060c07f403980160a4c0c3822b0f2e1ddc0c18e8b1d4200e441b80288077002c14991b308c2402a01cc00b0526061c115878f0f4a1e5c00c8e8b1dfe3a847808efb0cf200e401d848f066a09aca2c8eba807b0a841a1812a8017002c0124011a01619f4804400b8016051c005847f04a2004411e9689049a01f401e808f0096136c121800b044a1e3c3cd80b905ce0f8402083ef289202b401180b300da19f40224041849a012c26d80110172002c0a68023011e0fbc11e82510902010449580b704c620542578b348083002c23a8481049a012c26d807d002200f400e80b9029a008c188944904a208f4b4482250f2a1f44121834b05720d6c02385230e86) (ReplayFast.packedGroup 6 0x4f2019c0150a8e0904a0c8fb68057002c00a802b00660db4a24800b0a8e004c7508ec5114a3a2a019d4490056002c00a829300660904aa287970eb200d42a38927177e2f2c0da9046806b24047a140338056093c0058015052655143cb87f50f1e1fe43cd809d0482151c00985131f963ccc8058193006604446708fc3144e4004201900308623d02015c035004a0b0400a824f0482512400582932a8a1e54431801300563bf44f68ec48057002c14995450f221cf40098039005651ec862402b80160a4caa2879510c600aa01cd00b054226347db4035802a002c01a8efb19ca3a4a01ac241002a151ca24941920b100ce11a8fb70a524c0a015c03708c20d8c15040178026002c7698f0f2b1e3b0200ac47f004a0054009809e802b09d404e8105004a0b0415382bf06960904009800b240a14cc3c787950f22218c39e8015005600bc4bc80171d6e3c9c1d885f903e617044a340178026002c4bc810500560a9c00b841d00663ae47918f191e2211c40608f1f0f963c1a019c81b0f7200cc9c895391d6a158c2388f1b248226440ca403382523a9c75580c10cea549c751402b8026002c03d8f251da64e4479040178026002c74b8e8727223a4a00ac0250582041404e82bf0016481429987910e7a1e5c3ac87770026005c01a8025057e0b04120809d0029005e01780250582041404e82bf0016481429987970eb20a9c1208013002e0ebc1d880bd00ba26b43cb87770f1e00acadb8fbc805717e40f9859b0b8209ac32d8fc6802f00bc01282c1020a027415f800b240a14cc3c8873d0f2a218c3cb87590f1e1ee43cd824107320c5c00b841d00560a84480907320d64d8c06090688057004c05e841d0bf200e4015803301ee3eec0608fb88067334c832402b883a1ee43cd8563131a54a411a826b06ca0c440159539006600f4060909d050209fc2f181ca807b4284238899123c500ce84d8471008500ae81180610182404200bc02505820afc1208033004a0afc160802b0016481412083170bf2005c67c95372a7233d47a482e10ac608d413583651bce3d34188842304fe0cac072880a8057004c015810080730e2c08f4035a1e256dc81a4015802a41e448082a0802b03dc00a4033854224047a5402f808a0092015c01301ee3cb2010c3d91371005e795898d1e7100567df898d2061004e01280170072007401e809d056a0adc1208319062e0c34136802b002a034400984e1074a013c08282a7044a1e3c23881c7039e135c26e873507ae00840198035126e0be41ed802f078a260a01ac049295900ce0d4873904820274082800b006a0f6438989c9084e00cc84d91c7238a470c021c991237d00d604e82a700690086079929b166212540108bd0802b004c08282a7044a1e54431804f2e465c84a6a801508e2010a00ac013020a0a9c00586bd09b624f400a8331056217c431081348087004cb90809b2e46041415382250f1e1e94005805306425524b4e804709c61c1c025804302d6427c8528fc50872428a029c0132e4202a4a6a800b0562184430680650086228c0b5404387b214142518136805700e400992330a3e00ac270811929aa0054158402b85fe007401584dd008500d681195e123c500ae009803904da48cc28f809d056e0bfcb9094d501520ac4145964706421c24b90809b06225c8c919851b04da041415382250f2a218c3cb882f0f1e1e9423884e309ee00ac0cf8137090e12c401a404b80163a643188ebc808f002c56092b9203a478478780f723b900d601a90ad214e42aca699088806b2b0495c91d88057353415382250f2a1f6c00596ff07a6022c0b580a1184600ac4494033ab060edc02e8eb480571a9c2eb8165065e0d5a013c0db01be032200bc03d04820c6418b830d013a004c08282b7054e08943c78739007202c400b82b505fe00742388033006a13842f781d109ba014c023802b07b208c401384a50b9e25f419781c4806b004c01e824106320c5c1868039016200cc15a82b708e2027408282a7044a1e3c39c801705fe007401a84db1216011c01583d90946009c4be81170389011e01e8045862e008a01ac03d062e0c4415b801304820c641868039016200cc04e8105054e08943ca87db05fe007401a83d90046011401488a302ca045c9a34045820a002c03340278016481415382250f2a218c7248247004e22f44569682806b004c01e824106320c5c186803901620ad415b8471013a041415382250f1e1ce400b825705fe007401a802b84ba06f40158691133e2cba01ac2a7001605ec015816b006a4fa4ad84033802611c404e8105056e0a9c112878f0e72005c12b879510c60ad417f8039008a00cc0d484dd00ee03b42458acd157a2cbc4418675173d011635e84db08ae03b45668691219e2cba019c31104ae007404580330bae05942e28a292b2627ba019c17b27d228da00bc2e9053a0a7c19f80b704ae0ad404e82ff003a00e4009800b08e254cc91884b909ae133c26a842706221cd40218a35074a00cc7348017073e2d9c02a855d076e01140238049a5a205944be40479f1640448ad80fd237d0116a56817b27d213f2021cabd11062b5201ec013007211fc0528012807309dc00981050566002c15d82a7044a0ae41ad836706ca007434b8183007a00e4023403d8016060c00981050d2e0a240938161025e)) (q (ReplayFast.packedGroup 6 0x54005800100323c9478282011e41000600a80130002001c297801a800f000413c8001000e00262aa800d09b651cc00a800b04de0954116800d004a004c13b80510012077400e4009828600fa003c001002a004c00d4001800e0014a248011006e0004003801f004611ec0074007802a004c0468275004e00dc008818704561e5c3fa8023000e002401583df08a210c4b5a840080130054008801f004e00dc0c3822b0f2a1f4400982450011009e00a801f002200dc0c3822b0f2e1fd40138759002602341a58409006a5ad40169200806b004400a8013003e102401b818704561e5c3fa80270eb202341a591b3005b126c2af80872da2123a011c023000a008c00f8011006e061c11587970eb209146134027a2265ad48a24023803e004401b9689004e08ac3cb8759005a51248c585ad235d003eb44822b0f1e1ee400a800b04aa004c86391a9062622da003c0150026001c00780050045003e0038035003e00dc00a800b04aa5a2411587950fa200e403c85790736444c00783fb061100e601b8007006a5a2411587970eb2007c1cd9363231500d6000848300530054009802384ea0232003c023000e0914002801f0026005401b818704561e543e8839b0013444c863905d235e00a48db4007803e00dc00a80132d1208ac1cd81770f1e1e5c3c89113218e3e148d98ccf0cfa1ee43ac87610e7a021c003800900ae016424d848f184a03c4066829504e6157c436966e804700042418022805b4d8c8e44027806e005411187970eb2007c01c4023805a0e64000802307b20672011c01d004a004c00a808d06ce0d2c0828697003e102401b800b04aa088c3cb8761045a00d401387b10e3a008a01cd363223d00b60098015011a0d2c0828697003e1024016801c806b007c0098015011a0d2c00581731ec617ec040403188be043a00fc001002a004c00f84810119008631581e70205007e13a802506ce0d9400082c50696004401b95450f2a1f4400a8013001609ac010810f00623394001801f048a0fc497c8579089a525c44c82d31eb612bc184401f802200dcaa287970eb2151c00a800b04aa0f7c00f403180020094162801506ce0d2c1b2826b0042043c38a801d006209140a485c5004500c60128001058a004401b95450f2a1f4400a94490061008600e8011073600f401a822d004100d601b95450f2a1f4400a800b04aa00e42be8034807b0e6c01b95450f2a1f443cb87590a8e005437d80311f023e1ca0d8245244e015c0439427091d00e600990992076424c83d802920fd00d601b95450f2e1d8401383750f1e1e6c3d2854728b251741be88b90d4a063c2eb921f0e3a03c44328175252e1f4c143940f039615949eb403180263e1c7a18f591ea23e04014c67929f5008e00a800b14aa10ac6234021806e55143cb875902f6102c99b87df252e0102008c47f000300dc00a801300160144018834b077a088c3cb87770eb2060c008802900020214004802300420494062824502e5008600980150022002c01883bd0002091481a4001804200540058011006e004c01883bd04461e5c3ac877700a22f24042803904ea00d4000901517fa10c416a4039806e088c3cb87590022008404287f50eee4c0c000900c8043004401b801304461e5c3bb8105004243c4a519034804300540058183002200a401b801300620ef411187970eb201442a08bc9004609d401a80211f1a40541348926806b004401b82230f2e1d643bb80850002409a011c0150016060c0114011802200dc11180690f2d00be42283b880230044019802f0026005413a8050805f00bc00a800b002600c41de82450de6402a017c0150016004c01883bd048a0e6c8054011802a004c0288275002200542a3800b0306009400980512cf600a401785c506ca03145364011802a002c2be81270a8e060c01b801304461e4439e87950fa21e5c3fa87610f1e1ee4028834b260600cc8048fcb002200a46128ccf0936123c18485e30bc2001c00480570a1e083c9ab80cd052a02fc3e44033802a004c23e8030805f0054093800b030600dc009805106963ce433e8ccf005206bc247402bad6a1b0a00ad449013a0054005802b1dfe00dc00990c7049e0904b4491b320ba08ac02d878f0f2e1e443d2879b0f721d6439e9529046a0b8c170802f04ea09b48a990972b1e465c6818927201900be8d9968900163bfc6fb8013218e3e142d095b10bae1c8c87180f101de06cc43685ff02120432015d449004a00ac15f800b005e0db400a82c31e02004c76285f90d8a093c77e84e71df500bea24824f004a00ac16182bf002a0274009802f048209b45df8074805f0904005809d002a00bc0098523004a00ac15f82c30066076c53491b4806702740098015005e148c012802b057e0b0c2a3803322aa3e1c670918d122e064c84c4033813a005401780130a46009401b95450f221cf43ca88630f1e00ac15f85f90066032c362877f1f263da48494033a08e2634165402ba892002c00a8033004a0a4caa2802b006a093c3c7831704823acc011800b1dfa158c0098ec50a8e11cc77c85bf00d500d6009850c806751241278033002a151c0098035115e431201ac025062e00cc014800b002a0a4caa287970eb2151c49380f700ae016402d8bcb004a0c5c1e48033005602ec00a824120be352c1609047035a) (q (ReplayFast.packedGroup 3 0x94009800900a2013400780712dd5003e001800904da0004005836d000e0014006800f2d1208943c787a51e1200c400b400f802a002c00080192d1208941cd87911dfa3bec779873d06b1002613a8002800f00a4001c00b000604149fc801500020064009800528923b147808efb0cf250d2001c0150006004c13b80090119000e00a800b04aa00040098007001a0bac3c787970ff21fd400182d50016109c21884c52b0a3bfc0488e8a8007002c00682eb0f2e1fd400092832b0a000a003c00b000200349fc82eb07e2001c3cb87f5001e56140189282801f002c00a800100323bec77982011df9003623f8032800f) (ReplayFast.packedGroup 2 0x8279000500060068009002a002c00383bd012a003c2bc8079000a000c05d8001004a004c13a826d047e0074226805106da029c4ca8113258e01c4017805f004200ea007c009000e0014005800d07e1002600a800b000e0ef400989b9002a002c00383bd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33870 : (runProg 6 (evenMask 217) (s33870,get4 s33870 0) p33870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h26 h36 h40 h56 h82 h84 h86 h88 h102 h106 h108 h110
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7128,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4811 u72 72) u87 87),Z7852,(R u79 Z753 79)⟩,⟨Z1893,(R (R Z5598 u36 36) u96 96),Z1893,Z1893⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3866,Z7426,(R (R Z163 u12 12) u36 36)⟩,⟨Z1142,(R (R Z4962 u12 12) u87 87),Z1142,Z1142⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5828,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3093,Z6711,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),(R Z4134 u26 26),Z7640,(R u1 Z408 1)⟩,⟨Z1401,(R (R Z5088 u26 26) u87 87),Z1401,Z1401⟩,⟨(R Z2479 u40 40),Z6099,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z6847,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4515 u36 36) u96 96),Z7733,(R Z614 u108 108)⟩,⟨Z1629,(R (R Z5445 u87 87) u102 102),Z1629,Z1629⟩,⟨(R u56 Z2658 56),Z6414,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3456,(R Z6996 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7152 u40 40),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4838 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5676 u102 102),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6599,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3939 u102 102),(R (R Z7469 u40 40) u108 108),(R u1 Z201 1)⟩,⟨Z1273,(R (R Z4981 u12 12) u36 36),Z1273,Z1273⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨(R u63 Z3126 63),Z6738,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z4187,Z7659,Z455⟩,⟨Z1447,(R Z5110 u26 26),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z6876 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4600 u102 102),(R Z7752 u40 40),(R u79 Z658 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5479 u87 87) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),Z6463,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,(R Z7021 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3761,Z7332,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4867 u36 36) u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2024,(R Z5745 u96 96),Z2024,Z2024⟩,⟨Z3013,(R (R Z6634 u40 40) u108 108),Z3013,Z3013⟩⟩,⟨⟨Z256,(R Z4028 u72 72),Z7591,Z256⟩,⟨Z1327,(R (R Z5004 u12 12) u96 96),Z1327,Z1327⟩,⟨(R Z2319 u46 46),Z6008,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3188,Z6791,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z498 106),(R Z4364 u87 87),(R Z7681 u108 108),(R u106 Z498 106)⟩,⟨Z1494,(R Z5147 u96 96),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6236,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3324,Z6921,Z3324,Z3324⟩⟩,⟨⟨Z702,Z4704,Z7784,Z702⟩,⟨Z1798,(R Z5530 u26 26),Z1798,Z1798⟩,⟨Z2761,Z6498,Z2761,Z2761⟩,⟨Z3561,Z7067,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,Z7362,(R u1 Z102 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4911 u12 12) u36 36),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2105 u42 42),(R Z5781 u36 36),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,Z6668,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4078 u12 12) u96 96),(R Z7612 u40 40),(R u15 Z315 15)⟩,⟨Z1355,(R (R Z5025 u12 12) u102 102),Z1355,Z1355⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6042,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3220 110),(R Z6824 u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4407 u26 26),Z7706,(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),Z5179,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),Z6287,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4747 u12 12) u72 72),Z7817,(R u15 Z730 15)⟩,⟨Z1851,(R (R Z5553 u26 26) u102 102),Z1851,Z1851⟩,⟨(R u56 Z2860 56),Z6545,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3615,Z7110,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7132 u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5613 u36 36),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6576 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3875,(R Z7439 u108 108),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1235,(R (R Z4967 u12 12) u26 26),Z1235,Z1235⟩,⟨Z2191,Z5856,Z2191,Z2191⟩,⟨Z3108,Z6719,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z423 1),(R Z4147 u96 96),Z7644,(R u1 Z423 1)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5094 u87 87),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6119,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z6856 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),Z7738,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5453 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2683 84),Z6438,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3464,Z7001,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7157 u40 40),(R u65 Z30 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R Z4849 u36 36) u72 72) u96 96),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨(R u106 Z2997 106),Z6607,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3980 u72 72),Z7476,(R u65 Z225 65)⟩,⟨Z1282,(R Z4986 u12 12),Z1282,Z1282⟩,⟨(R Z2240 u108 108),Z5982,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z4322 u87 87),Z7665,(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1456,Z5115,Z1456,Z1456⟩,⟨(R u113 Z2532 113),Z6146,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z6883,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z671,(R Z4616 u102 102),Z7757,Z671⟩,⟨(R u106 Z1758 106),(R Z5508 u87 87),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2731 113),Z6472,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R Z7029 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7344,(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),(R Z4882 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2029,(R (R Z5753 u36 36) u102 102),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z6644 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4044 u72 72),Z7596,(R Z270 u22 22)⟩,⟨(R Z1336 u82 82),(R (R Z5010 u12 12) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 Z2330 110),Z6017,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3199,Z6810,Z3199,Z3199⟩⟩,⟨⟨Z502,(R Z4371 u26 26),Z7689,Z502⟩,⟨Z1499,(R Z5155 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6251,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z6927 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u110 Z707 110),Z4732,Z7794,(R u110 Z707 110)⟩,⟨Z1808,(R (R Z5534 u26 26) u96 96),Z1808,Z1808⟩,⟨(R u86 Z2788 86),Z6522,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3578,Z7081,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,Z7369,(R u65 Z115 65)⟩,⟨(R Z1075 u87 87),(R Z4917 u12 12),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2112 106),(R Z5790 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3075,Z6672,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4086 u12 12) u102 102),(R Z7618 u108 108),(R u79 Z341 79)⟩,⟨Z1366,(R Z5032 u12 12),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6064,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,Z6829,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z556 79),(R Z4420 u26 26),Z7711,(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),(R (R Z5418 u26 26) u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),Z6310,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z6983,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4754 u26 26) u72 72),(R (R Z7824 u40 40) u108 108),(R u15 Z741 15)⟩,⟨Z1860,(R (R Z5558 u26 26) u102 102),Z1860,Z1860⟩,⟨(R u56 (R (R Z2882 u24 24) u40 40) 56),(R Z6549 u108 108),(R u56 (R (R Z2882 u24 24) u40 40) 56),(R u56 (R (R Z2882 u24 24) u40 40) 56)⟩,⟨Z3619,Z7115,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3677,(R Z7140 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z767 15),(R (R Z4820 u26 26) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R (R Z5654 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6582 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,Z7447,(R u84 Z181 84)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z4971 u12 12) u26 26),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2198,Z5890,Z2198,Z2198⟩,⟨(R Z3118 u108 108),Z6725,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u102 102),Z7649,(R u65 Z434 65)⟩,⟨Z1424,(R Z5101 u87 87),Z1424,Z1424⟩,⟨(R u49 Z2515 49),Z6124,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6862,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4556 u36 36) u102 102),Z7742,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2693 84),Z6448,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3732,(R Z7165 u108 108),Z35⟩,⟨Z935,(R (R Z4855 u72 72) u96 96),Z935,Z935⟩,⟨Z2004,(R (R Z5715 u36 36) u96 96),Z2004,Z2004⟩,⟨Z3004,Z6619,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3996 u26 26) u72 72),Z7568,(R u65 Z233 65)⟩,⟨Z1287,(R (R Z4991 u12 12) u96 96),Z1287,Z1287⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z5992,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z486,(R (R Z4334 u87 87) u102 102),(R Z7671 u40 40),Z486⟩,⟨Z1470,(R Z5128 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6151 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),Z6890,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,Z4632,(R Z7762 u108 108),Z682⟩,⟨Z1785,(R (R Z5512 u26 26) u102 102),Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z6486,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7036,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7353,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4899 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z5759 u36 36) u102 102),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3049 127),(R Z6651 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4050 u12 12),(R Z7600 u108 108),(R u86 Z281 86)⟩,⟨(R Z1340 u82 82),(R (R Z5015 u12 12) u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u110 Z2377 110),Z6023,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u110 Z3209 110),Z6815,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z506,(R (R Z4378 u26 26) u96 96),Z7694,Z506⟩,⟨Z1510,(R Z5163 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z6961,Z3351,Z3351⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4738 u12 12) u72 72),(R Z7801 u40 40),(R u110 Z713 110)⟩,⟨Z1813,(R (R Z5540 u26 26) u96 96),Z1813,Z1813⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6535,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3585,(R Z7100 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7381 u40 40),(R u65 Z126 65)⟩,⟨(R u86 Z1111 86),(R (R Z4953 u12 12) u87 87),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5803 u102 102),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3083,(R Z6683 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z364,(R Z4098 u12 12),Z7630,Z364⟩,⟨Z1382,(R Z5045 u12 12),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6078,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6838,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z594,(R Z4470 u96 96),(R Z7717 u40 40),Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5422 u26 26) u87 87) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6330 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6987 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R Z4764 u72 72),(R Z7831 u40 40),(R u79 Z745 79)⟩,⟨(R Z1868 u108 108),(R Z5579 u26 26),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2912,Z6557,Z2912,Z2912⟩,⟨Z3635,Z7119,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R Z7147 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R (R Z4825 u26 26) u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1930,(R (R Z5663 u36 36) u102 102),Z1930,Z1930⟩,⟨(R Z2986 u42 42),Z6591,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,Z7452,(R Z189 u72 72)⟩,⟨Z1264,(R (R Z4977 u12 12) u26 26),Z1264,Z1264⟩,⟨Z2211,(R Z5935 u108 108),Z2211,Z2211⟩,⟨(R Z3122 u108 108),Z6733,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,Z7654,(R u65 Z447 65)⟩,⟨(R u84 Z1435 84),(R (R Z5105 u26 26) u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6132,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3264,(R Z6868 u40 40),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4584 u36 36),Z7747,(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5469 u36 36) u87 87),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6454,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7016 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7172,(R u1 Z39 1)⟩,⟨(R u84 Z951 84),(R (R Z4862 u36 36) u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2010,(R (R Z5723 u96 96) u102 102),Z2010,Z2010⟩,⟨(R u106 Z3008 106),Z6627,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,(R (R Z4008 u72 72) u96 96),Z7587,Z244⟩,⟨Z1320,(R Z5000 u12 12),Z1320,Z1320⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4350 u87 87),Z7676,(R u106 Z492 106)⟩,⟨Z1480,(R (R Z5139 u96 96) u102 102),Z1480,Z1480⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨Z3318,(R Z6896 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u46 46),Z4680,Z7773,(R Z694 u46 46)⟩,⟨(R Z1789 u36 36),(R (R Z5522 u26 26) u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,Z6494,Z2750,Z2750⟩,⟨Z3553,Z7060,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R Z7357 u108 108),(R u1 Z90 1)⟩,⟨Z1037,(R (R Z4907 u12 12) u26 26),Z1037,Z1037⟩,⟨Z2083,(R Z5775 u36 36),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z6656 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4068 u12 12) u26 26),Z7606,(R u15 Z305 15)⟩,⟨Z1345,(R (R Z5020 u12 12) u36 36),Z1345,Z1345⟩,⟨(R u110 Z2384 110),Z6028,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3214,Z6820,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4388 u26 26) u102 102),Z7699,(R u15 Z531 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5168,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6972,Z3357,Z3357⟩⟩,⟨⟨(R u110 Z717 110),(R (R (R Z4742 u12 12) u72 72) u102 102),(R Z7810 u108 108),(R u110 Z717 110)⟩,⟨Z1845,(R (R Z5546 u26 26) u36 36),Z1845,Z1845⟩,⟨(R u63 Z2826 63),Z6540,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z7106,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7397,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4957 u12 12) u87 87) u102 102),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2171 106),(R Z5813 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3087,Z6702,Z3087,Z3087⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4114 u12 12),Z7635,(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R Z5050 u12 12),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u46 46),Z6090,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u63 Z3241 63),Z6842,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,Z4496,(R Z7725 u108 108),Z605⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5429 u26 26) u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6407,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z6992,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4801 u72 72) u87 87),Z7842,(R u79 Z749 79)⟩,⟨Z1873,(R Z5587 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2921 49),Z6562,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3642,(R Z7123 u108 108),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7129,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z4812 u72 72) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z5602 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R Z7429 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z4964 u12 12) u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2182 106),Z5831,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,Z6712,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),(R Z4135 u26 26),Z7641,(R u1 Z414 1)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z5090 u87 87),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u110 Z2494 110),Z6106,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3251 127),Z6848,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4518 u96 96) u102 102),(R Z7734 u40 40),(R Z615 u108 108)⟩,⟨(R Z1630 u24 24),(R Z5446 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6416,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3458,Z6998,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3706,(R (R Z7153 u40 40) u108 108),(R u65 Z27 65)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4845 u72 72),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5679 u102 102),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6600,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3974 u12 12) u72 72),(R Z7472 u40 40),(R u1 Z211 1)⟩,⟨Z1274,(R (R Z4982 u12 12) u102 102),Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z5968,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6739,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4188,(R Z7660 u40 40),Z459⟩,⟨Z1452,(R Z5111 u26 26),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6142 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z6877 u108 108),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4604 u102 102),(R Z7753 u40 40),(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),(R Z5486 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2718 49),Z6464,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3506,Z7024,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7333,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4872 u72 72) u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2025,(R Z5748 u96 96),Z2025,Z2025⟩,⟨Z3018,(R (R Z6635 u40 40) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z258,(R Z4032 u72 72),(R Z7592 u108 108),Z258⟩,⟨Z1330,(R (R Z5006 u12 12) u96 96),Z1330,Z1330⟩,⟨(R u110 Z2326 110),(R Z6010 u108 108),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3190,Z6792,Z3190,Z3190⟩⟩,⟨⟨Z499,(R Z4366 u87 87),Z7685,Z499⟩,⟨Z1495,(R (R Z5148 u36 36) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6242,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z6922,Z3325,Z3325⟩⟩,⟨⟨Z703,Z4708,(R Z7788 u108 108),Z703⟩,⟨Z1799,(R Z5531 u26 26),Z1799,Z1799⟩,⟨(R u56 Z2764 56),Z6510,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3574,Z7072,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7363 u40 40),(R u1 Z103 1)⟩,⟨(R u86 Z1057 86),(R (R Z4912 u12 12) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2107 u42 42),(R Z5784 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,Z6669,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4079 u12 12) u96 96),(R (R Z7613 u40 40) u108 108),(R u15 Z317 15)⟩,⟨Z1356,(R (R Z5027 u12 12) u102 102),Z1356,Z1356⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6050,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3221,Z6826,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z550 79),(R Z4415 u26 26),(R Z7707 u108 108),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),Z5183,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z6288,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z6980,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4749 u12 12) u72 72),(R (R Z7818 u40 40) u108 108),(R u15 Z731 15)⟩,⟨Z1854,(R (R Z5554 u26 26) u102 102),Z1854,Z1854⟩,⟨(R u56 Z2870 56),Z6546,(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3616,(R Z7111 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z7134,(R u1 Z11 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4816 u26 26) u36 36) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R Z5616 u36 36),Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z6578,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3876,Z7444,(R u84 Z175 84)⟩,⟨Z1247,(R (R (R Z4968 u12 12) u26 26) u96 96),Z1247,Z1247⟩,⟨Z2192,Z5859,Z2192,Z2192⟩,⟨Z3110,Z6721,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z424 1),(R Z4148 u96 96),(R Z7645 u40 40),(R u1 Z424 1)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5097 u87 87),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6857,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4540 u96 96),Z7739,(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2687,Z6444,Z2687,Z2687⟩,⟨Z3465,(R Z7004 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,Z7160,(R u65 Z31 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R Z4850 u72 72) u96 96) u102 102),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1990,(R (R (R Z5708 u36 36) u96 96) u102 102),Z1990,Z1990⟩,⟨Z2998,Z6608,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3990 u72 72) u87 87),(R Z7481 u108 108),(R u65 Z226 65)⟩,⟨Z1283,(R Z4987 u12 12),Z1283,Z1283⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6743 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z4326 u87 87) u96 96),(R Z7667 u40 40),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1464,(R Z5116 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6147,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z6885,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z676,(R Z4618 u102 102),Z7758,Z676⟩,⟨(R Z1761 u102 102),(R Z5509 u26 26),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6474 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3522,(R Z7030 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7346 u40 40),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R Z4889 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2061,(R (R Z5755 u36 36) u102 102),Z2061,Z2061⟩,⟨(R u63 Z3031 63),(R Z6646 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4046 u72 72),Z7597,(R Z271 u22 22)⟩,⟨Z1337,(R (R Z5011 u12 12) u96 96),Z1337,Z1337⟩,⟨(R u110 Z2331 110),Z6018,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R Z3200 u46 46),(R Z6811 u40 40),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4374 u26 26),(R Z7690 u40 40),(R u106 Z503 106)⟩,⟨Z1500,(R Z5156 u36 36),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6253,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3335,Z6931,Z3335,Z3335⟩⟩,⟨⟨Z708,(R (R Z4733 u12 12) u72 72),Z7795,Z708⟩,⟨Z1809,(R (R Z5536 u26 26) u96 96),Z1809,Z1809⟩,⟨(R u86 Z2797 86),Z6530,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3579,Z7097,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7376,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4919 u12 12),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2113 106),(R Z5791 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3079,(R Z6678 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4087 u12 12) u102 102),Z7620,(R u79 Z344 79)⟩,⟨Z1369,(R Z5034 u12 12),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6066,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6832 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4434 u102 102),(R (R Z7713 u40 40) u108 108),(R u79 Z557 79)⟩,⟨(R Z1549 u96 96),(R (R Z5419 u26 26) u87 87),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2622 113),Z6311,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z6984,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u72 72),(R (R Z7825 u40 40) u108 108),(R u79 Z742 79)⟩,⟨Z1863,(R Z5560 u26 26),Z1863,Z1863⟩,⟨(R u56 (R (R Z2883 u24 24) u40 40) 56),(R Z6550 u108 108),(R u56 (R (R Z2883 u24 24) u40 40) 56),(R u56 (R (R Z2883 u24 24) u40 40) 56)⟩,⟨Z3620,Z7116,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7142,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z4821 u26 26) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R Z5655 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R Z6583 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z182,Z3880,(R Z7448 u108 108),Z182⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z4973 u12 12) u26 26),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2199,Z5915,Z2199,Z2199⟩,⟨Z3119,(R Z6726 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),Z4160,Z7650,(R u65 Z437 65)⟩,⟨(R u84 Z1428 84),(R Z5102 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2516 49),Z6126,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),(R Z6863 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4566 u36 36),(R Z7743 u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5463 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u120 120),Z6450,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3491,(R Z7011 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7166 u108 108),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4857 u72 72) u96 96),Z936,Z936⟩,⟨Z2006,(R (R Z5716 u36 36) u96 96),Z2006,Z2006⟩,⟨(R u106 Z3005 106),Z6621,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4002 u72 72),Z7577,(R u65 Z237 65)⟩,⟨Z1315,(R (R Z4992 u12 12) u36 36),Z1315,Z1315⟩,⟨(R (R Z2265 u12 12) u42 42),Z5994,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3163 127),Z6769,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z488,(R (R Z4336 u87 87) u102 102),(R Z7672 u40 40),Z488⟩,⟨Z1471,(R Z5129 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z6152 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z6891,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z685,Z4644,Z7766,Z685⟩,⟨(R Z1786 u36 36),(R Z5517 u26 26),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6487,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7056,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3793,Z7354,(R Z87 u82 82)⟩,⟨(R u84 Z1016 84),(R Z4900 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R Z5760 u36 36) u102 102),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3050 127),(R Z6652 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4052 u12 12),Z7602,(R u86 Z290 86)⟩,⟨Z1341,(R (R Z5016 u12 12) u36 36),Z1341,Z1341⟩,⟨(R u110 Z2378 110),Z6025,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3210,Z6816,Z3210,Z3210⟩⟩,⟨⟨Z512,(R (R Z4379 u26 26) u96 96),Z7695,Z512⟩,⟨Z1516,(R Z5164 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6260,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z6962,Z3352,Z3352⟩⟩,⟨⟨Z714,(R (R Z4739 u12 12) u72 72),(R Z7802 u40 40),Z714⟩,⟨Z1814,(R (R Z5541 u26 26) u96 96),Z1814,Z1814⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6536,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7382 u40 40),(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),(R (R Z4954 u12 12) u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5805 u102 102),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3084,(R Z6686 u108 108),Z3084,Z3084⟩⟩,⟨⟨(R Z374 u24 24),(R Z4100 u12 12),Z7631,(R Z374 u24 24)⟩,⟨Z1383,(R Z5046 u12 12),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6079,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z6839,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z599,(R Z4478 u102 102),Z7720,Z599⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5425 u26 26) u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6344,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,Z6989,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u72 72),(R Z7832 u40 40),(R u79 Z746 79)⟩,⟨(R Z1869 u108 108),(R Z5582 u26 26),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2914 49),Z6558,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3637,Z7120,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z7149,(R u65 Z23 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4827 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1931,(R Z5668 u36 36),Z1931,Z1931⟩,⟨(R Z2987 u26 26),Z6595,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z194,Z3884,(R Z7456 u108 108),Z194⟩,⟨Z1265,(R (R Z4978 u12 12) u26 26),Z1265,Z1265⟩,⟨Z2215,Z5954,Z2215,Z2215⟩,⟨(R Z3123 u108 108),Z6735,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4176,(R Z7655 u108 108),(R u65 Z449 65)⟩,⟨Z1436,(R (R Z5106 u26 26) u102 102),Z1436,Z1436⟩,⟨(R u113 Z2525 113),Z6134,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6869 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4587 u36 36),(R Z7748 u40 40),(R u79 Z647 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5471 u36 36) u87 87),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6455,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R (R Z7017 u40 40) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7297,(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z4863 u36 36) u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2013,(R (R Z5724 u96 96) u102 102),Z2013,Z2013⟩,⟨Z3009,Z6628,Z3009,Z3009⟩⟩,⟨⟨Z247,(R (R Z4012 u36 36) u72 72),Z7588,Z247⟩,⟨Z1321,(R Z5001 u12 12),Z1321,Z1321⟩,⟨(R Z2316 u46 46),(R Z6002 u40 40),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3175,Z6783,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z495 106),(R Z4352 u87 87),Z7677,(R u106 Z495 106)⟩,⟨Z1483,(R Z5140 u96 96),Z1483,Z1483⟩,⟨(R u49 Z2542 49),Z6164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R Z695 u46 46),Z4688,Z7774,(R Z695 u46 46)⟩,⟨Z1791,(R (R Z5523 u26 26) u102 102),Z1791,Z1791⟩,⟨Z2753,Z6495,Z2753,Z2753⟩,⟨Z3557,(R Z7061 u40 40),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,Z7359,(R u1 Z91 1)⟩,⟨Z1038,(R Z4908 u12 12),Z1038,Z1038⟩,⟨Z2096,(R Z5777 u36 36),Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6662,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u12 12),(R Z7607 u108 108),(R u15 Z308 15)⟩,⟨Z1349,(R (R Z5021 u12 12) u102 102),Z1349,Z1349⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6030,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3215 110),Z6821,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4398 u26 26),(R Z7700 u108 108),(R u79 Z539 79)⟩,⟨(R u86 Z1531 86),Z5170,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2593 u82 82),(R Z6276 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,Z6974,Z3359,Z3359⟩⟩,⟨⟨Z718,(R (R Z4743 u12 12) u72 72),(R Z7811 u108 108),Z718⟩,⟨Z1847,(R (R Z5547 u26 26) u36 36),Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R Z6541 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3602,Z7107,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7413,Z139⟩,⟨(R u86 Z1122 86),(R (R Z4958 u12 12) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2172 106),(R Z5816 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3088,Z6703,Z3088,Z3088⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4116 u12 12),(R Z7636 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,(R Z5052 u12 12),Z1392,Z1392⟩,⟨(R (R Z2476 u40 40) u46 46),Z6091,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u63 Z3247 63),(R Z6843 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z608,Z4498,(R Z7726 u108 108),Z608⟩,⟨Z1619,(R (R Z5430 u26 26) u87 87),Z1619,Z1619⟩,⟨Z2645,Z6410,Z2645,Z2645⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7846 u108 108),(R u79 Z750 79)⟩,⟨Z1880,(R Z5588 u36 36),Z1880,Z1880⟩,⟨(R u49 Z2927 49),Z6563,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3644,Z7125,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7130 u40 40),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z4813 u26 26) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5607 u96 96),Z1896,Z1896⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3873,Z7431,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z4965 u12 12) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5853,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3101,Z6713,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),(R Z4136 u26 26),Z7642,(R u1 Z415 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5091 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u110 Z2495 110),Z6107,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3252 127),Z6854,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4519 u96 96) u102 102),Z7735,(R Z616 u108 108)⟩,⟨(R Z1631 u24 24),(R Z5450 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3460,Z6999,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7155 u40 40),(R u65 Z28 65)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4847 u72 72),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5683,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u106 Z2994 106),(R Z6603 u40 40),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3976 u12 12) u72 72),(R Z7473 u40 40),(R u1 Z213 1)⟩,⟨Z1277,(R Z4983 u12 12),Z1277,Z1277⟩,⟨(R Z2237 u108 108),Z5970,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6740,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4314 u26 26) u87 87),(R Z7662 u108 108),(R (R Z480 u12 12) u26 26)⟩,⟨Z1454,(R Z5113 u26 26),Z1454,Z1454⟩,⟨(R u113 Z2530 113),(R Z6143 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6881,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4606 u102 102),(R Z7754 u108 108),(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),(R Z5487 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2719 49),(R Z6466 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7025,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3763,(R Z7338 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4877 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2027,(R Z5749 u96 96),Z2027,Z2027⟩,⟨(R u63 Z3019 63),(R (R Z6636 u40 40) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z262,(R Z4034 u72 72),Z7594,Z262⟩,⟨Z1333,(R (R Z5007 u12 12) u96 96),Z1333,Z1333⟩,⟨(R u110 Z2328 110),(R Z6011 u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3195,Z6808,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z500 106),(R Z4368 u87 87),Z7687,(R u106 Z500 106)⟩,⟨Z1496,(R Z5152 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6244,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u110 Z704 110),Z4716,(R Z7789 u108 108),(R u110 Z704 110)⟩,⟨Z1800,(R (R (R Z5532 u26 26) u36 36) u96 96),Z1800,Z1800⟩,⟨(R u56 Z2767 56),Z6511,(R u56 Z2767 56),(R u56 Z2767 56)⟩,⟨Z3575,(R Z7075 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7365 u108 108),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z4913 u12 12),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2108 u42 42),(R Z5785 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3073,Z6670,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4080 u12 12) u96 96),(R Z7615 u40 40),(R u15 Z318 15)⟩,⟨Z1361,(R (R Z5028 u12 12) u102 102),Z1361,Z1361⟩,⟨Z2401,Z6062,Z2401,Z2401⟩,⟨(R u110 Z3222 110),Z6827,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4418 u26 26),Z7709,(R u79 Z551 79)⟩,⟨(R u86 Z1543 86),Z5189,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2609 49),Z6291,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,Z6981,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4750 u12 12) u72 72),(R Z7820 u40 40),(R u15 Z732 15)⟩,⟨Z1856,(R (R Z5555 u26 26) u102 102),Z1856,Z1856⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6547,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩,⟨Z3617,Z7112,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7135,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4817 u26 26) u72 72) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,(R Z5621 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2953 113),Z6579,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z176,Z3877,Z7445,Z176⟩,⟨Z1254,(R (R (R Z4969 u12 12) u26 26) u36 36),Z1254,Z1254⟩,⟨Z2193,Z5865,Z2193,Z2193⟩,⟨Z3112,Z6723,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R Z4152 u36 36),Z7646,(R u1 Z426 1)⟩,⟨(R u84 Z1422 84),(R Z5098 u87 87),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6860,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4550 u96 96),Z7740,(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5455 u87 87) u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2688 84),Z6445,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7162,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4853 u72 72) u96 96),Z917,Z917⟩,⟨(R Z2001 u40 40),(R (R Z5712 u36 36) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3001 106),(R Z6610 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3992 u72 72) u87 87),(R Z7482 u108 108),(R u65 Z227 65)⟩,⟨Z1285,(R Z4989 u12 12),Z1285,Z1285⟩,⟨Z2248,Z5990,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4328 u87 87) u96 96),(R (R Z7668 u40 40) u108 108),(R (R Z484 u26 26) u42 42)⟩,⟨Z1465,(R Z5117 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z6888,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z677,(R Z4620 u102 102),(R Z7760 u108 108),Z677⟩,⟨Z1765,(R (R Z5510 u26 26) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6476 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,Z7034,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7348 u108 108),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4890 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5756 u36 36) u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3037 63),(R Z6647 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4047 u72 72),(R Z7598 u40 40),(R Z272 u22 22)⟩,⟨(R Z1338 u82 82),(R (R (R Z5012 u12 12) u36 36) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨(R Z3201 u46 46),Z6812,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4375 u26 26),Z7691,(R u106 Z504 106)⟩,⟨Z1503,(R Z5157 u102 102),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6254,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3341,(R Z6941 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z709,(R (R (R Z4736 u12 12) u72 72) u87 87),(R (R Z7798 u40 40) u108 108),Z709⟩,⟨Z1810,(R (R Z5537 u26 26) u96 96),Z1810,Z1810⟩,⟨(R (R Z2800 u102 102) u120 120),Z6531,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3581,Z7098,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R Z7377 u40 40),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4920 u12 12),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2116 106),(R Z5792 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3080,(R Z6679 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4088 u12 12) u102 102),Z7622,(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R Z5035 u12 12),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6833,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,(R Z4436 u102 102),(R Z7715 u40 40),Z562⟩,⟨Z1553,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2623 113),Z6312,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z6985 u40 40),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u72 72) u96 96),(R (R Z7826 u40 40) u108 108),(R u79 Z743 79)⟩,⟨(R Z1865 u108 108),(R Z5565 u26 26),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R (R Z2884 u24 24) u40 40) 56),(R Z6551 u108 108),(R u56 (R (R Z2884 u24 24) u40 40) 56),(R u56 (R (R Z2884 u24 24) u40 40) 56)⟩,⟨Z3632,Z7117,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7143,(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R (R Z4822 u26 26) u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R Z5661 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R Z6584 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z183 84),Z3881,Z7450,(R u84 Z183 84)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z4974 u12 12) u26 26),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2204,Z5930,Z2204,Z2204⟩,⟨(R Z3120 u108 108),Z6729,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,Z7651,(R u65 Z440 65)⟩,⟨Z1430,(R Z5103 u26 26),Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z6130,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z6864 u40 40) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u36 36),Z7745,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5464 u36 36) u87 87) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6451,Z2700,Z2700⟩,⟨Z3493,Z7013,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7170,(R u1 Z37 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4858 u72 72) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2007,(R (R Z5717 u96 96) u102 102),Z2007,Z2007⟩,⟨Z3006,Z6622,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4006 u72 72) u96 96),Z7578,(R u65 Z238 65)⟩,⟨Z1317,(R (R Z4993 u12 12) u102 102),Z1317,Z1317⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z5996,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6774 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4340 u87 87),(R Z7673 u108 108),(R u106 Z489 106)⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z6158,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6893,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z688,Z4648,Z7767,Z688⟩,⟨(R Z1787 u36 36),(R Z5520 u26 26),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6490,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,Z7057,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7355 u40 40),Z88⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4903 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5762 u36 36),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3051 127),(R Z6654 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4062 u12 12) u87 87),Z7604,(R (R Z295 u72 72) u102 102)⟩,⟨Z1343,(R (R Z5017 u12 12) u36 36),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6026,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3211 110),Z6817,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4386 u26 26) u102 102),Z7696,(R u15 Z524 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5166,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2572 113),Z6264,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,Z6970,Z3353,Z3353⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R Z4740 u12 12) u72 72) u96 96),Z7805,(R u110 Z715 110)⟩,⟨Z1815,(R (R (R Z5542 u26 26) u36 36) u102 102),Z1815,Z1815⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6538,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3591,(R Z7102 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R Z7389 u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4955 u12 12) u87 87) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5807 u102 102),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3085,(R Z6687 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z375 u40 40),(R Z4104 u12 12),Z7632,(R Z375 u40 40)⟩,⟨Z1388,(R Z5047 u12 12),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6081 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),Z6840,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z602,(R Z4480 u102 102),Z7722,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5426 u26 26) u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6347,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6990,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R Z4767 u72 72),(R Z7834 u108 108),(R u79 Z747 79)⟩,⟨(R Z1870 u108 108),(R Z5583 u26 26),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2917 49),Z6559,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3639,(R Z7121 u40 40),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7150,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4828 u36 36) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R Z5670 u36 36),Z1934,Z1934⟩,⟨(R (R Z2988 u26 26) u42 42),Z6596,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z199 1),Z3885,(R Z7463 u108 108),(R u1 Z199 1)⟩,⟨Z1267,(R Z4979 u12 12),Z1267,Z1267⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨Z3124,Z6736,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7657,(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),(R Z5107 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z6872,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4588 u36 36),(R (R Z7749 u40 40) u108 108),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5472 u36 36) u87 87),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2712 49),Z6456,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3500,(R Z7019 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3759,Z7322,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z953 84),(R (R Z4864 u36 36) u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2015,(R Z5730 u96 96),Z2015,Z2015⟩,⟨(R u106 Z3010 106),(R Z6631 u40 40),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z249,(R (R Z4016 u72 72) u102 102),Z7589,Z249⟩,⟨Z1324,(R (R (R Z5002 u12 12) u36 36) u96 96),Z1324,Z1324⟩,⟨(R Z2317 u46 46),Z6006,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3177,Z6787,Z3177,Z3177⟩⟩,⟨⟨Z496,(R Z4354 u87 87),(R Z7679 u108 108),Z496⟩,⟨Z1490,(R Z5144 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6166,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R Z696 u46 46),Z4692,(R (R Z7777 u40 40) u108 108),(R Z696 u46 46)⟩,⟨Z1796,(R Z5526 u26 26),Z1796,Z1796⟩,⟨(R u56 Z2755 56),Z6496,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3559,Z7065,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7360,(R u1 Z92 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4909 u12 12),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2099,(R Z5778 u36 36),Z2099,Z2099⟩,⟨(R u127 Z3062 127),Z6663,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u12 12),Z7609,(R u15 Z309 15)⟩,⟨Z1350,(R (R Z5023 u12 12) u102 102),Z1350,Z1350⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6031,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3216,(R Z6822 u40 40),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z543 79),(R Z4400 u26 26),Z7704,(R u79 Z543 79)⟩,⟨Z1532,Z5171,Z1532,Z1532⟩,⟨Z2594,Z6283,Z2594,Z2594⟩,⟨Z3372,(R Z6975 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4745 u12 12) u72 72),Z7815,(R u15 Z726 15)⟩,⟨Z1848,(R (R Z5550 u26 26) u36 36),Z1848,Z1848⟩,⟨(R u127 Z2849 127),(R Z6543 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,Z7108,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7422,Z141⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4960 u12 12) u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5823,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3091,Z6706,Z3091,Z3091⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4120 u12 12),Z7637,(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R Z5053 u12 12),Z1393,Z1393⟩,⟨(R Z2477 u46 46),Z6094,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3248 127),Z6845,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z612,Z4500,Z7730,Z612⟩,⟨(R Z1627 u24 24),(R (R Z5433 u36 36) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,Z6411,Z2647,Z2647⟩,⟨Z3452,(R Z6994 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z7847 u108 108),(R u79 Z751 79)⟩,⟨Z1886,Z5596,Z1886,Z1886⟩,⟨(R u49 Z2929 49),Z6564,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3647,Z7126,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7131,(R u1 Z8 1)⟩,⟨Z758,(R (R Z4814 u26 26) u72 72),Z758,Z758⟩,⟨Z1897,(R (R Z5608 u36 36) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3874,Z7432,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z4966 u12 12) u26 26),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z3106,Z6718,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z420 1),(R Z4146 u96 96),Z7643,(R u1 Z420 1)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z5092 u36 36) u87 87),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨(R Z2505 u108 108),Z6112,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3253 127),Z6855,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4520 u96 96) u102 102),(R Z7736 u108 108),(R Z617 u108 108)⟩,⟨Z1659,(R Z5452 u87 87),Z1659,Z1659⟩,⟨(R u84 Z2682 84),(R Z6430 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3462,Z7000,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7156 u40 40),(R u65 Z29 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4848 u72 72),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1977,Z5686,Z1977,Z1977⟩,⟨Z2995,(R Z6604 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z221 65),(R Z3978 u72 72),(R Z7474 u108 108),(R u65 Z221 65)⟩,⟨Z1280,(R Z4985 u12 12),Z1280,Z1280⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3137 63),(R Z6741 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4316 u26 26) u87 87),Z7664,(R (R Z481 u12 12) u42 42)⟩,⟨Z1455,(R Z5114 u26 26),Z1455,Z1455⟩,⟨(R u113 Z2531 113),(R Z6144 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z6882,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z669,(R Z4608 u102 102),Z7756,Z669⟩,⟨(R u106 Z1753 106),(R Z5504 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2727 113),Z6470,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3519,(R Z7028 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7343,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z4879 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2028,(R Z5752 u96 96),Z2028,Z2028⟩,⟨(R u63 Z3024 63),(R Z6642 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4036 u72 72),Z7595,(R Z268 u22 22)⟩,⟨(R Z1335 u82 82),(R (R Z5008 u12 12) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 Z2329 110),(R Z6012 u108 108),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3198 u46 46),Z6809,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4370 u26 26),Z7688,(R u106 Z501 106)⟩,⟨Z1497,(R Z5153 u36 36),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6248,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3327,(R Z6925 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u110 Z706 110),Z4720,(R Z7790 u108 108),(R u110 Z706 110)⟩,⟨Z1801,(R (R (R Z5533 u26 26) u96 96) u102 102),Z1801,Z1801⟩,⟨(R Z2778 u22 22),(R Z6514 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3577,Z7079,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z113,Z3828,Z7368,Z113⟩,⟨(R u86 Z1059 86),(R Z4916 u12 12),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2110 106),(R Z5788 u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3074,Z6671,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4082 u12 12) u36 36),(R Z7617 u40 40),(R u15 Z320 15)⟩,⟨Z1364,(R Z5030 u12 12),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6063,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3223 110),Z6828,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4419 u26 26),Z7710,(R u79 Z555 79)⟩,⟨(R u86 Z1544 86),Z5192,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,Z6982,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4753 u72 72) u87 87),(R Z7821 u40 40),(R u15 Z739 15)⟩,⟨Z1857,(R (R Z5557 u26 26) u102 102),Z1857,Z1857⟩,⟨(R u56 (R Z2881 u24 24) 56),Z6548,(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3618,(R Z7113 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7136,(R u1 Z16 1)⟩,⟨(R u15 Z766 15),(R (R Z4818 u26 26) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R (R Z5653 u36 36) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z6580,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R Z7446 u40 40),(R u84 Z177 84)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z4970 u12 12) u26 26) u102 102),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2197,Z5868,Z2197,Z2197⟩,⟨Z3115,(R Z6724 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z429,(R Z4154 u102 102),(R Z7647 u108 108),Z429⟩,⟨Z1423,(R Z5100 u87 87),Z1423,Z1423⟩,⟨(R u49 Z2514 49),Z6123,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6861,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4552 u96 96),(R Z7741 u40 40),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5460 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2689 84),Z6446,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3488,(R Z7009 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R Z7164 u108 108),(R u65 Z34 65)⟩,⟨Z934,(R (R Z4854 u72 72) u96 96),Z934,Z934⟩,⟨(R Z2002 u40 40),(R (R Z5713 u36 36) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3003 106),(R Z6611 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3994 u26 26) u72 72),Z7567,(R u65 Z232 65)⟩,⟨Z1286,(R Z4990 u12 12),Z1286,Z1286⟩,⟨(R (R Z2263 u36 36) u42 42),Z5991,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),Z6746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z4332 u36 36) u87 87),(R Z7670 u40 40),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1466,Z5126,Z1466,Z1466⟩,⟨(R u113 Z2535 113),(R Z6150 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z6889,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z679,Z4628,(R Z7761 u108 108),Z679⟩,⟨Z1783,(R (R Z5511 u26 26) u36 36),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6482,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,Z7035,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z7352,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4894 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5757 u36 36) u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3045 127),(R Z6648 u40 40),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4048 u72 72),Z7599,(R Z273 u22 22)⟩,⟨(R Z1339 u82 82),(R (R Z5013 u12 12) u36 36),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6022,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3208,(R Z6813 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z505 106),(R Z4376 u26 26),(R Z7692 u108 108),(R u106 Z505 106)⟩,⟨Z1504,(R Z5161 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3342,Z6959,Z3342,Z3342⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4737 u12 12) u26 26) u72 72),(R Z7800 u40 40),(R u110 Z712 110)⟩,⟨Z1812,(R (R Z5538 u26 26) u96 96),Z1812,Z1812⟩,⟨Z2806,Z6534,Z2806,Z2806⟩,⟨Z3582,Z7099,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R (R Z7378 u40 40) u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4952 u12 12) u26 26) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2135,(R Z5802 u102 102),Z2135,Z2135⟩,⟨Z3081,(R Z6682 u108 108),Z3081,Z3081⟩⟩,⟨⟨Z354,(R Z4092 u12 12),(R Z7626 u108 108),Z354⟩,⟨Z1381,(R Z5042 u12 12),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6834 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z593,Z4462,(R Z7716 u40 40),Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5421 u26 26) u36 36) u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6316,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3403,Z6986,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4758 u36 36) u72 72),(R Z7830 u40 40),(R u79 Z744 79)⟩,⟨(R Z1866 u108 108),(R Z5576 u26 26),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R (R Z2885 u24 24) u40 40) 56),(R Z6552 u108 108),(R u56 (R (R Z2885 u24 24) u40 40) 56),(R u56 (R (R Z2885 u24 24) u40 40) 56)⟩,⟨Z3633,Z7118,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7144,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z4824 u26 26) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R Z5662 u96 96),Z1923,Z1923⟩,⟨Z2966,Z6590,Z2966,Z2966⟩⟩,⟨⟨(R u84 Z187 84),Z3882,Z7451,(R u84 Z187 84)⟩,⟨Z1262,(R (R Z4975 u12 12) u26 26),Z1262,Z1262⟩,⟨Z2210,(R Z5934 u108 108),Z2210,Z2210⟩,⟨(R Z3121 u108 108),Z6730,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R Z7653 u40 40),(R u65 Z446 65)⟩,⟨(R u84 Z1434 84),(R (R Z5104 u26 26) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2521 49),Z6131,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3263 127),(R Z6867 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4576 u36 36),Z7746,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5467 u36 36) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6453,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,Z7015,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3739,Z7171,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4859 u36 36) u72 72) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2009,(R (R Z5721 u96 96) u102 102),Z2009,Z2009⟩,⟨(R u106 Z3007 106),Z6623,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4007 u72 72) u96 96),(R Z7581 u40 40),(R u65 Z239 65)⟩,⟨Z1318,(R Z4994 u12 12),Z1318,Z1318⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z5999,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z6776,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z491,(R Z4348 u87 87),Z7675,Z491⟩,⟨Z1479,(R (R Z5138 u36 36) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z6894 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u46 46),Z4676,Z7768,(R Z693 u46 46)⟩,⟨(R Z1788 u36 36),(R (R Z5521 u26 26) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6492,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,Z7058,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,Z7356,(R u1 Z89 1)⟩,⟨Z1023,(R (R Z4906 u12 12) u87 87),Z1023,Z1023⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5763 u36 36),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6655 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R (R Z4064 u12 12) u87 87),(R Z7605 u40 40),Z300⟩,⟨Z1344,(R (R Z5019 u12 12) u36 36),Z1344,Z1344⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6027,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3213 110),Z6819,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4387 u26 26) u102 102),Z7697,(R u15 Z530 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5167,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),Z6270,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,Z6971,Z3355,Z3355⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R Z4741 u12 12) u36 36) u72 72),Z7806,(R u110 Z716 110)⟩,⟨Z1817,(R (R Z5545 u26 26) u36 36),Z1817,Z1817⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6539,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3595,Z7104,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R Z7391 u108 108),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4956 u12 12) u36 36) u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 Z2170 106),(R Z5812 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,(R Z6688 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4108 u12 12),Z7633,(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,(R Z5049 u12 12),Z1389,Z1389⟩,⟨Z2454,(R Z6082 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3240 63),(R Z6841 u40 40),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z603,Z4492,(R Z7724 u108 108),Z603⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5427 u26 26) u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z6991,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4799 u26 26) u72 72) u87 87),Z7841,(R u79 Z748 79)⟩,⟨Z1871,(R Z5586 u26 26),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6561,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3641,Z7122,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,Z7151,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5671 u36 36),Z1943,Z1943⟩,⟨(R (R Z2989 u26 26) u42 42),Z6598,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7468 u40 40),(R u1 Z200 1)⟩,⟨Z1268,(R (R Z4980 u12 12) u96 96),Z1268,Z1268⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z6737,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7658,(R u65 Z452 65)⟩,⟨(R Z1443 u96 96),(R Z5109 u26 26),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6873,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4598 u102 102),(R Z7751 u40 40),(R u79 Z657 79)⟩,⟨(R Z1735 u36 36),(R (R Z5477 u87 87) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2713 49),Z6460,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3501,(R Z7020 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7331,(R u1 Z42 1)⟩,⟨(R Z969 u87 87),(R (R Z4866 u36 36) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2016,(R Z5731 u96 96),Z2016,Z2016⟩,⟨(R u106 Z3011 106),(R Z6632 u40 40),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z251,(R Z4020 u72 72),(R Z7590 u40 40),Z251⟩,⟨Z1326,(R (R (R Z5003 u12 12) u96 96) u102 102),Z1326,Z1326⟩,⟨(R Z2318 u46 46),Z6007,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3184,Z6790,Z3184,Z3184⟩⟩,⟨⟨Z497,(R Z4356 u87 87),(R Z7680 u108 108),Z497⟩,⟨Z1491,(R Z5146 u96 96),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6168,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R Z697 u46 46),Z4696,(R Z7782 u108 108),(R Z697 u46 46)⟩,⟨Z1797,(R Z5528 u26 26),Z1797,Z1797⟩,⟨(R u56 Z2756 56),Z6497,(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3560,Z7066,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7361,(R u1 Z100 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4910 u12 12) u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2104 u42 42),(R Z5779 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4076 u12 12),Z7611,(R u15 Z314 15)⟩,⟨Z1351,(R (R Z5024 u12 12) u102 102),Z1351,Z1351⟩,⟨(R u110 Z2390 110),Z6040,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3217 110),Z6823,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4404 u26 26),(R Z7705 u40 40),(R u79 Z544 79)⟩,⟨Z1533,Z5178,Z1533,Z1533⟩,⟨(R u49 Z2595 49),Z6284,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z6977 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4746 u12 12) u72 72),Z7816,(R u15 Z728 15)⟩,⟨Z1850,(R (R Z5551 u26 26) u102 102),Z1850,Z1850⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6544 u40 40),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3614,Z7109,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3864,Z7424,(R (R Z162 u12 12) u20 20)⟩,⟨Z1141,(R (R Z4961 u12 12) u87 87),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5826,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3092,Z6707,Z3092,Z3092⟩⟩,⟨⟨Z406,(R Z4130 u87 87),(R Z7638 u108 108),Z406⟩,⟨Z1394,(R Z5056 u12 12),Z1394,Z1394⟩,⟨(R (R Z2478 u40 40) u46 46),Z6095,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3249 127),Z6846,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4508,Z7731,(R Z613 u108 108)⟩,⟨(R Z1628 u24 24),(R (R Z5443 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u56 Z2652 56),Z6412,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3455,Z6995,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4804 u72 72) u87 87) u102 102),(R Z7848 u108 108),(R u79 Z752 79)⟩,⟨Z1892,Z5597,Z1892,Z1892⟩,⟨(R u49 Z2930 49),Z6566,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3649,Z7127,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33870 ok33870)
