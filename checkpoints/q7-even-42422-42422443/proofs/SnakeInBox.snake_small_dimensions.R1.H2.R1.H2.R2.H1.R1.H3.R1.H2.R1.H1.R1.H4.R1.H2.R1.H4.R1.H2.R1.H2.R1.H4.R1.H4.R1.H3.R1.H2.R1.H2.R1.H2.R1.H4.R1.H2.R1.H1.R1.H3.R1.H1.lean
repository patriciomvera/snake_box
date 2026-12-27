import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 9002776810074652622884) (lf 57349)) (node (lf 127005875364007) (lf 1117010366271782998) (lf 127005875364007) (lf 127005875364007)) (node (lf 134705007239381) (lf 131948912312364) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936103172250681444) (lf 14967079004) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 756683911430455428) (lf 14228676643) (lf 115460130095146) (lf 756683911430455428)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 139103053766869) (lf 963875879816708160) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 837761900606865448) (lf 129757942218856) (lf 3422724115)) (node (lf 1581213) (lf 981901277469032476) (lf 1581213) (lf 1581213)) (node (lf 9003074085041038983332) (lf 1004400582565707784) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2105473) (lf 8117513223126915891208) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 837769597188259894) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 1117009267095699496) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314358828) (lf 14966620196) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457325) (lf 990868890009927692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3162467) (lf 990882084149461028) (lf 1597575)) (node (lf 57728185999369) (lf 1135039058432458864) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038939215151126) (lf 1080980470479323182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 1044932977064927282) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944059559947) (lf 927831143100301328) (lf 108863597101106) (lf 15944059559947)) (node (lf 2007219) (lf 9298275985030361579536) (lf 2007219) (lf 2007219)) (node (lf 12987084341976450695256) (lf 1080980472626806862) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732084845) (lf 7305541231908302716936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 1134999476013858856) (lf 972888576092618808) (lf 5838921751)) (node (lf 1441222253865320480) (lf 9150666010240467468316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1908841) (lf 765688908842614796) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 738667308461096972) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237135) (lf 116561320296506) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 819750793317302316) (lf 1941725) (lf 1941725)) (node (lf 7449731119) (lf 1099000915631702052) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 8560262104693537964044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 8707854084876131860516) (lf 4630683653)) (node (lf 25841543503883) (lf 756683908678221840) (lf 25841543503883) (lf 25841543503883)) (node (lf 66526963769431) (lf 1135023666544738358) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 134155384815672) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 85764860043292) (lf 108864805060676) (lf 1140973575)) (node (lf 1107989974220161190) (lf 864776894657429532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 136353669906528) (lf 1925351) (lf 1925351)) (node (lf 17249050845) (lf 8707601867903835865096) (lf 17249050845) (lf 17249050845))) (node (node (lf 118757994446984) (lf 119859854393388) (lf 7748542345840383574084) (lf 118757994446984)) (node (lf 1630279) (lf 7084333443002902364200) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1062972117002059788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326221) (lf 7969741114352389636108) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 981891934036115520) (lf 1581217) (lf 1581217)) (node (lf 1974479) (lf 1135007169977434156) (lf 1974479) (lf 1974479)) (node (lf 1657386792662171752) (lf 1062940778773078054) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260741) (lf 458772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 127554489745446) (lf 11208351879)) (node (lf 59926403915789) (lf 7084333429808762830864) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855819) (lf 9150566947541339553850) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643491687329514818043960) (lf 990900776048754758) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 120959835799626) (lf 9346855575561)) (node (lf 12550824107) (lf 7084369465202851627036) (lf 12550824107) (lf 12550824107)) (node (lf 7852630117) (lf 1135026961187078234) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 120955406614536) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 837765199141748782) (lf 8707908153360427843666) (lf 1286173)) (node (lf 7047159877) (lf 8855274917277769089064) (lf 7047159877) (lf 7047159877)) (node (lf 15906726091) (lf 122608834625556) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 108861046964236) (lf 3490079) (lf 3490079))) (node (node (lf 10773348923200854310916) (lf 1080977173353726030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605361361107) (lf 113256140750892) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896947) (lf 1826872) (lf 7986896947) (lf 7986896947)) (node (lf 3342667) (lf 1062957271447273492) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 108862657576996) (lf 155655)) (node (lf 8486322021408760414342) (lf 119859854442586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 990910679573217476) (lf 1135039055815114796) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1675407239156768868) (lf 15839256684) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5033517067) (lf 878294295977984016) (lf 129753781469226) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 981901276663726096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766813) (lf 981890278326222912) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 1044953867785855064) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 116559508168744) (lf 990889780730855474) (lf 14161207443)) (node (lf 138551351525532) (lf 1135023664799907868) (lf 138551351525532) (lf 138551351525532)) (node (lf 7986798631) (lf 909801897895477256) (lf 7986798631) (lf 7986798631)) (node (lf 8658067521) (lf 9003001974662858768392) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 116561320263734) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 9150548923247225389096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 1004410480049553444) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 7969876222341210996748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3342691) (lf 7969876235535350530084) (lf 1335443)) (node (lf 92919941079177) (lf 6198808649475800924176) (lf 92919941079177) (lf 92919941079177)) (node (lf 135804250415303) (lf 1080959575597514798) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 122608700391480) (lf 16443547861) (lf 16443547861))) (node (node (lf 9887652990688889487364) (lf 963859940119330832) (lf 127555295051826) (lf 9887652990688889487364)) (node (lf 1499191) (lf 6862945485923151052828) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450662432) (lf 9298140911126400680014) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227619436) (lf 8707493781512778776584) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1761431) (lf 107214061027372) (lf 990907372917112888) (lf 1761431)) (node (lf 581699) (lf 819747494782402600) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 14966423564) (lf 7047258153) (lf 7047258153)) (node (lf 3219847) (lf 7748371178268217606156) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 107214866743354) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062970471896088716) (lf 116559909863468) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194287) (lf 122606687027238) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 9003074034455920082956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 93469628776486) (lf 13221568645)) (node (lf 102816082649227) (lf 783705503087034384) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564384981) (lf 954868686601584698) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 945863680263340100) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 783715955829489692) (lf 120959433146436) (lf 3154239495)) (node (lf 35737953558569) (lf 981870486713892892) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 1135043459767304312) (lf 1990891) (lf 1990891)) (node (lf 16980484317) (lf 8117315064743311228936) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107144219) (lf 131948911886371) (lf 8560280149878373056580) (lf 6107144219)) (node (lf 127008023109831) (lf 9150368779262130241576) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 91265840758804) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490065) (lf 93467883945996) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 16107815056) (lf 102261024309292) (lf 16107815056) (lf 16107815056)) (node (lf 132507192107241) (lf 14966669354) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 14093533204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 909818389160460326) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 7084369458605781860368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191345281055680184474) (lf 954876383585747008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 945866978798223434) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971784716) (lf 107212853477404) (lf 118761349382226) (lf 1224996691971784716)) (node (lf 16845856939) (lf 954868684588318748) (lf 16845856939) (lf 16845856939)) (node (lf 7852564517) (lf 1117024657037197408) (lf 7852564517) (lf 7852564517)) (node (lf 2105567) (lf 882780298319167496) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 927837191689322542) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477229060987322376) (lf 8855301938875533361192) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16846250187) (lf 122609640030228) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 120955675049996) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 119860995842138) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 14227865644) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 13289119814) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 6272640672762163413028) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 120957285662756) (lf 1106053)) (node (lf 22542605918217) (lf 1135026965952036954) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269854716100) (lf 8043645202929371578414) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664576213) (lf 16376127604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 8560172049193664806954) (lf 13624254603)) (node (lf 16308953267) (lf 1135023663994601488) (lf 16308953267) (lf 16308953267)) (node (lf 1135028616763703452) (lf 1080969471202164800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 945853788618670227) (lf 92369916264488) (lf 8707836078174203740210) (lf 945853788618670227)) (node (lf 516143) (lf 9150548916650155622428) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1044909887320743944) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 9395404812) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 100066497658934) (lf 1319063) (lf 1319063)) (node (lf 1663117) (lf 9150566937645734903848) (lf 1663117) (lf 1663117)) (node (lf 1135039063399416036) (lf 1004413778584485924) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195187) (lf 8560181039900245147660) (lf 3195187) (lf 3195187)))) (node (node (node (lf 872488965) (lf 3178861) (lf 7969885242734605287460) (lf 872488965)) (node (lf 92919873962120) (lf 702640713149677584) (lf 92919873962120) (lf 92919873962120)) (node (lf 135804116066455) (lf 9298276001523035996206) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 115455096930360) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 89619862126608) (lf 13288128568) (lf 9731940491)) (node (lf 65424767508519) (lf 8043537106642709839900) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 117661972037718) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 891787497707831304) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 107214866432044) (lf 1062968266563715128) (lf 14429642887)) (node (lf 1630403) (lf 116559507193896) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 882782499154460684) (lf 8121032745) (lf 8121032745)) (node (lf 3318163) (lf 9002749775282748817420) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 927847087293972544) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 837769590141796396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 882795691481792532) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3342709) (lf 8707628905994274553894) (lf 1105927)) (node (lf 837765199679471754) (lf 927820693310373904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 8855364999165921312826) (lf 1794139) (lf 1794139)) (node (lf 70926621122617) (lf 990899676537126980) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 115462009143366) (lf 11745239183)) (node (lf 1405158271937331240) (lf 1134992876326191132) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990819) (lf 9298140915524447191126) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 8560054936911655288840) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 136350381572140) (lf 8560235114981610897478) (lf 12550643867)) (node (lf 1035945575395639430) (lf 7896026211044618059816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 778260) (lf 8255283307) (lf 8255283307)) (node (lf 3277077) (lf 7305676342096147333132) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 63228026183699) (lf 927847081589604396) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175177961) (lf 1004410480452206634) (lf 16175177961) (lf 16175177961)) (node (lf 3424585) (lf 15838576660) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1140924423) (lf 3359103) (lf 8560262118987189125158) (lf 1140924423)) (node (lf 131403384971431) (lf 8855274904083629555728) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 9150512907644345892928) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1044946171204460618) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956873) (lf 1134996726765027356) (lf 134154512400466) (lf 9731956873)) (node (lf 138001260044443) (lf 8855301932278463594524) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 74773166194696) (lf 15638241477) (lf 15638241477)) (node (lf 2056415) (lf 7305793433487435923464) (lf 2056415) (lf 2056415))) (node (node (lf 14832345243) (lf 981891932828155950) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 927833888658145320) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 127550328922132) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 7231925394598193938444) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 131955623747696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206032956583854226) (lf 117654187327532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 13556768842) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 8707610890496253411364) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 882795691481956388) (lf 1597573)) (node (lf 57727112241161) (lf 136352529055840) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106488855) (lf 9298023799943902789678) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 1004410480989077554) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624369291) (lf 864770297587589136) (lf 8707854088174666743850) (lf 13624369291)) (node (lf 102816619585683) (lf 9298140877041540218896) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 6124949611188743929864) (lf 16846250171) (lf 16846250171))) (node (node (lf 151734014066692) (lf 1080956277062393896) (lf 909835981346619448) (lf 151734014066692)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 122604941901836) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 1062926485121302540) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 1135014320695902262) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 1134999473396383784) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 1004423674189283364) (lf 7584211023) (lf 7584211023)) (node (lf 3178809) (lf 9002920912068589207564) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 8707809048879858073636) (lf 1409392645)) (node (lf 127554691580040) (lf 756683905188560912) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061472918) (lf 981901279213862966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 127556167467064) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 14764703800) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 9297915703657241051164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 1080983771564343386) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 90169080578056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10738647176) (lf 113262784528428) (lf 7969885260326791331908) (lf 10738647176)) (node (lf 1459221259480481796) (lf 1080956277062205480) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915945) (lf 1004421473555382284) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 747674507715854348) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 116561320345664) (lf 1319069) (lf 1319069)) (node (lf 16040714439) (lf 963870381587218476) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 1004421475300212774) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 1044926379994693652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 108862791794726) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 79171280011280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104575551798932480008470554) (lf 8043744288718243676218) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926621024313) (lf 1098986074036666436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 129755660517446) (lf 13892706439)) (node (lf 67623924949035) (lf 8043564128240474112028) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 9298239994716249522262) (lf 7315726437) (lf 7315726437)) (node (lf 1007711) (lf 108860778528776) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 138546787147820) (lf 8707908146763358076998) (lf 12550627467)) (node (lf 4765294601) (lf 9297978760649094119464) (lf 4765294601) (lf 4765294601)) (node (lf 8255266891) (lf 14965735444) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 9002776796880513089548) (lf 3473693) (lf 3473693))) (node (node (lf 10773096719422698307588) (lf 981897981551394894) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12470512453668770955282) (lf 105559559241772) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 1062972119015325738) (lf 1990771) (lf 1990771)) (node (lf 3195211) (lf 127550328602644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 11408965674) (lf 11342520455)) (node (lf 1071961176664260774) (lf 8043645186436697161744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 116561118232640) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284696) (lf 1004421478253002834) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805715081) (lf 92363473387560) (lf 134154915053656) (lf 10805715081)) (node (lf 16980123835) (lf 8043708243428550230044) (lf 16980123835) (lf 16980123835)) (node (lf 15906676901) (lf 747672311309844488) (lf 15906676901) (lf 15906676901)) (node (lf 2023615) (lf 7969885227341442498568) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 1080971124630487086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328519691862294538) (lf 963886879764824104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 1004393987374891044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 8560090967907697573900) (lf 3162411) (lf 3162411))) (node (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704738771155) (lf 119853210615852) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 14497079384) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 7305676355290286866468) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 97867541135396) (lf 90117)) (node (lf 6715398561535624495238) (lf 1117010368419266646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704738771141) (lf 136347495694380) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407239156768882) (lf 15570108479) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1138699) (lf 734172510832263184) (lf 118758665027626) (lf 1138699)) (node (lf 32439284424723) (lf 927820694518611984) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733455517) (lf 8855401031261475225664) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 134155988795496) (lf 5570207763)) (node (lf 2072769) (lf 116558702313500) (lf 2072769) (lf 2072769)) (node (lf 1892455) (lf 74773166489608) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 8560262102494514708488) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 878304194132918326) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 1135023665605214248) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 1004400584444756004) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506477) (lf 1044912086343680012) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3228003) (lf 1044925280483213348) (lf 1204363)) (node (lf 10920940888539839889416) (lf 1135039060579942512) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 103367511432038939215052822) (lf 1117009267498352686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 1062972119552196658) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944059559941) (lf 927848735286345744) (lf 115460666966066) (lf 15944059559941)) (node (lf 16443138213) (lf 756690502258327580) (lf 16443138213) (lf 16443138213)) (node (lf 12986944728738600517664) (lf 1117009269645836366) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727732019293) (lf 7748263089678137262088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237139) (lf 1135014319756378152) (lf 1044946171204288568) (lf 1237139)) (node (lf 140750441922720) (lf 9298239962830412316700) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642343) (lf 1004396184787566604) (lf 66528037642343) (lf 66528037642343)) (node (lf 1157563659344281792) (lf 7231862344203410636812) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 837765192095219756) (lf 1810573) (lf 1810573)) (node (lf 16175194347) (lf 765703202493775910) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 8560280119092047478796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 58827831894059) (lf 8855193839290336739344) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120901719) (lf 963870382258569270) (lf 8120901719) (lf 8120901719)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 89620667007004) (lf 111063828348996) (lf 3154255887)) (node (lf 1107989974220161174) (lf 927827290380140572) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 138552693194848) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 6272640657369000624136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14496825480) (lf 10939531308) (lf 8560199085085080240196) (lf 14496825480)) (node (lf 5839118407) (lf 954858789788827688) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621465828) (lf 1099000914021089292) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8560036924712169029644) (lf 3375377) (lf 3375377))) (node (node (lf 12953329809) (lf 105564055797824) (lf 12953329809) (lf 12953329809)) (node (lf 1695889) (lf 927843783054671916) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723052) (lf 1062972118746890278) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 13153894420) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 129753513033766) (lf 13355835527)) (node (lf 1351139264859291684) (lf 954858788178214928) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 120410684874907) (lf 1080966172667281466) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445145505848) (lf 1044943972181205062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 127556905664586) (lf 10035172900632860393480)) (node (lf 12550824091) (lf 954863187030097948) (lf 12550824091) (lf 12550824091)) (node (lf 7315693637) (lf 9150666044325327929434) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 127552476479496) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 878304193596047406) (lf 8560280160873489334360) (lf 15944730714125)) (node (lf 5973254153) (lf 9150422822457658785832) (lf 5973254153) (lf 5973254153)) (node (lf 15906726059) (lf 111057050353684) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 111060070252556) (lf 3178789) (lf 3178789))) (node (node (lf 11342749829) (lf 1135020366734786638) (lf 11342749829) (lf 11342749829)) (node (lf 120410819158163) (lf 1117005965339246636) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 13154902084) (lf 7718199347) (lf 7718199347)) (node (lf 3359055) (lf 1044943972181000212) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 111061680865316) (lf 155659)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098999269854716114) (lf 1135043453861691436) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028083) (lf 15838576735) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722763) (lf 89619861700624) (lf 134151828045866) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 116557897007120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353237) (lf 8855419045659984740416) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 1062968266563772504) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 963877533915988008) (lf 1062947375842525234) (lf 12013756563)) (node (lf 532543) (lf 8043744272225569259548) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 945830694914506760) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 8707908112678497615880) (lf 8658034801) (lf 8658034801))) (node (node (lf 778255) (lf 963877534855512118) (lf 778255) (lf 778255)) (node (lf 1663173) (lf 9298122875837170237480) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 891802892548751396) (lf 16175177957) (lf 16175177957)) (node (lf 3506479) (lf 8560172032700990390284) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3211625) (lf 8560172045895129923620) (lf 1597587)) (node (lf 128104447402149) (lf 702640709660016656) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311441649815) (lf 1116988373153349678) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513108) (lf 108858027065400) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9887652997286160605194) (lf 963877532305375248) (lf 129754318340146) (lf 9887652997286160605194)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1135020364117311566) (lf 843877) (lf 843877)) (node (lf 14020102025499227619420) (lf 738665108095533064) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159251) (lf 100066497314860) (lf 1044950569250865208) (lf 12282159251)) (node (lf 614467) (lf 837761893560320040) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 801717705861644300) (lf 8121098345) (lf 8121098345)) (node (lf 3227907) (lf 8117306059743079727116) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1080966176089964602) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 95663954444332) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 747687700647411732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 6567806593440074252326) (lf 11074117765)) (node (lf 129205167055019) (lf 819734300642869264) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711885015) (lf 7896071256936496496698) (lf 16711885015) (lf 16711885015)) (node (lf 9150697582724241866934) (lf 1004418178778546244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 127556503011396) (lf 5301985295)) (node (lf 66524816023607) (lf 85768349777948) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 981902372954128470) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 8560036922513145774088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 131952334995500) (lf 8707908145663846449220) (lf 6107389979)) (node (lf 1035945575865442498) (lf 6863008542915004121128) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 122606686879764) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522833) (lf 6567806579146423091212) (lf 3522833) (lf 3522833))) (node (node (lf 352291) (lf 1116998271643877440) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1080966172666970156) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 801734198536060970) (lf 16175194349) (lf 16175194349)) (node (lf 3227975) (lf 14496235540) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 990883183661088806) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 954863186224791568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675162) (lf 8043708263219759530048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 972888576562495562) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1224996691971784712) (lf 1080953531236483100) (lf 120960372670546) (lf 1224996691971784712)) (node (lf 16845856923) (lf 7896071240443822080028) (lf 16845856923) (lf 16845856923)) (node (lf 6778560549) (lf 1135039055815114848) (lf 6778560549) (lf 6778560549)) (node (lf 2105535) (lf 891787497708126216) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875818004) (lf 116559910821934) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1477237858288320520) (lf 9150449844055423057960) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16846250155) (lf 118753631862804) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 127552744914956) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 119860996104282) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 131955623329836) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 13288333382) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 91270471270436) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 127554355527716) (lf 1138821)) (node (lf 57727112241189) (lf 131952334995552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 864786792409727022) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 16375513183) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 8707746001783609655338) (lf 11476787339)) (node (lf 12550824083) (lf 963849491537641488) (lf 12550824083) (lf 12550824083)) (node (lf 794719) (lf 1116998268757999680) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243008891726479364) (lf 107213658783784) (lf 8707908135768241799218) (lf 1243008891726479364)) (node (lf 1581247) (lf 9298122869240100470812) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1062924286098661384) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 801717702841499660) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 107214598307894) (lf 1319055) (lf 1319055)) (node (lf 14832722117) (lf 9298140890235679752232) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 1004418176631062564) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 8707754992490189996044) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 8560181053094384680996) (lf 1409359877)) (node (lf 127554691580068) (lf 8855139796094808195088) (lf 127554691580068) (lf 127554691580068)) (node (lf 9076798002144061571270) (lf 954868686333149238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 122609640030264) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 107212048171024) (lf 13556596792) (lf 10537246859)) (node (lf 30239992635415) (lf 756690505747988508) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 1080981572541087830) (lf 942187) (lf 942187)) (node (lf 16980599029) (lf 990866690986377224) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429905047) (lf 105564055535660) (lf 1044956066809086008) (lf 14429905047)) (node (lf 1663171) (lf 963862685005742120) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 909804096918732812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326211) (lf 6272640659568023879692) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 927848738507571264) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 864791188308672556) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 945847187588923430) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 891802890870751252) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 97867675353126) (lf 1543577607)) (node (lf 1053944579064422562) (lf 116557896581136) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398278219) (lf 116560715579450) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 1044942872669577284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 118760544075846) (lf 11745222795)) (node (lf 1405189058262908968) (lf 7084333436405832597532) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1597603) (lf 1080981565830070358) (lf 1597603) (lf 1597603)) (node (lf 1056863) (lf 97865662087176) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 136352529055788) (lf 8560262136579375169606) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 819747497601056808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1826836) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 8117333081340843999244) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 116562058305614) (lf 1400995) (lf 1400995)) (node (lf 12470512453668972421186) (lf 116561117970476) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952557) (lf 1004418177033715754) (lf 17248952557) (lf 17248952557)) (node (lf 3457353) (lf 16375513108) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 8560280133385698639910) (lf 2751602697)) (node (lf 131403384971407) (lf 7600923328666862616592) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 9298086860234290741312) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185305) (lf 1062960569982378058) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88520417976457) (lf 1135014318951071772) (lf 120960775323736) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 122604673466376) (lf 15638241445) (lf 15638241445)) (node (lf 2056383) (lf 7969876220142187741192) (lf 2056383) (lf 2056383))) (node (node (lf 10805813389) (lf 95668451147822) (lf 10805813389) (lf 10805813389)) (node (lf 12175328519692063694914) (lf 8855364989270316662824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722712109) (lf 129749620613140) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 7305712370893166362636) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 131955624009840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 1080981565829988396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 14966931530) (lf 16846315699) (lf 16846315699)) (node (lf 3293523) (lf 93469494558756) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 891802890870915108) (lf 1138823)) (node (lf 31338833158153) (lf 138549404860512) (lf 31338833158153) (lf 31338833158153)) (node (lf 65426781003847) (lf 9150512897748741242926) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 1004411580500721714) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 8707908131370195288106) (lf 13624500363)) (node (lf 133603213598867) (lf 1080943082923098128) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 9298276011418640646208) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 76974940848136) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 1080971124227833896) (lf 990900775847247928) (lf 1243008891726479364)) (node (lf 1581121) (lf 1080949679992864796) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004392886252634124) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 6125057699778824273932) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 864793393975787578) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 9150666016837537234984) (lf 1810629) (lf 1810629)) (node (lf 7584210991) (lf 1044925280483532836) (lf 7584210991) (lf 7584210991)) (node (lf 3211577) (lf 8117513225325939146764) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8117540260117842952228) (lf 2483134469)) (node (lf 127554691563656) (lf 6715371526736136437776) (lf 127554691563656) (lf 127554691563656)) (node (lf 9076798001593970114710) (lf 116560447143990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 127550328922168) (lf 16712130791) (lf 16712130791))) (node (node (lf 702640716170477700) (lf 1135014318145765392) (lf 15570108472) (lf 702640716170477700)) (node (lf 100617327796375) (lf 783712100156801052) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 1117012568583372890) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 7231862342004387381256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118757994446984) (lf 14228676652) (lf 8117459212916736180292) (lf 118757994446984)) (node (lf 15369674949) (lf 1116985074618040360) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803301) (lf 990868890211549196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 963875884313002048) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 100062001020972) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 990883183862710310) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 1062940778772611092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 111061815083046) (lf 10134560903)) (node (lf 24741897609229) (lf 1080943082922672144) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 963872581281824826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 1099000917779185732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 134153707094086) (lf 13892968591)) (node (lf 11584834533905444192282) (lf 8855220867485170778140) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852597349) (lf 9298276023513268551766) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 111059801817096) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 138551552344108) (lf 9003056051943247773766) (lf 14698111115)) (node (lf 7047159879) (lf 7084387486198430908456) (lf 7047159879) (lf 7047159879)) (node (lf 7181262891) (lf 107758515421204) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 97865930522636) (lf 3490077) (lf 3490077))) (node (node (lf 10773348923201055662114) (lf 113260637192270) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410953392339) (lf 1080969471201902636) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986913395) (lf 1099000916034355242) (lf 7986913395) (lf 7986913395)) (node (lf 3244363) (lf 891820483057057812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 3539327) (lf 107763548586026) (lf 9731907717)) (node (lf 1071961176664260750) (lf 864770299735310352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846489067610) (lf 1080980471687282752) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1121531563521933528) (lf 990907373118521426) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720655664502898824) (lf 107213658357800) (lf 127558113624156) (lf 720655664502898824)) (node (lf 1532061) (lf 927827291588378652) (lf 1532061) (lf 1532061)) (node (lf 16443547845) (lf 1004393985495842824) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 8117459179931387346952) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 1116988376039227438) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 981901278274338856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 1004396186398179364) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309867) (lf 882782497342423052) (lf 3309867) (lf 3309867))) (node (node (lf 100616656707719) (lf 117658683703382) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007206611) (lf 1080983764853276716) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867123) (lf 14496292952) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473751) (lf 7748398213060121411620) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 11006312484) (lf 155653)) (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134705007206597) (lf 138546787385388) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675405039932162148) (lf 15570821224) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 120957688315946) (lf 2885787659)) (node (lf 63225878470707) (lf 9150512881256066826256) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353243) (lf 9150548936441364922432) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 990910671653404760) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 878307491728326696) (lf 134156257230956) (lf 5570453523)) (node (lf 16980123805) (lf 1080980469271363612) (lf 16980123805) (lf 16980123805)) (node (lf 7047274567) (lf 882780300131205128) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 8560280116893024223240) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 864791194952532022) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 963862685677174824) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 122606552809508) (lf 16175177963) (lf 16175177963)) (node (lf 3359023) (lf 1062926485121597452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3260771) (lf 1062939679261130788) (lf 1335435)) (node (lf 10920940896786378440712) (lf 1135043456478969976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311441748167) (lf 1135023666007867438) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 1099000916571226162) (lf 16980549861) (lf 16980549861))) (node (node (lf 24740957921293) (lf 116559172468752) (lf 118759201898546) (lf 24740957921293)) (node (lf 2007205) (lf 6420223628153316507676) (lf 2007205) (lf 2007205)) (node (lf 106390194929471084095537184) (lf 963883576398102606) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366109) (lf 8117197971152999383048) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237127) (lf 95668450738220) (lf 1062960569982206008) (lf 1237127)) (node (lf 1597507) (lf 9298275991627431346204) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 12818939916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 981891933633462330) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 864786790262095916) (lf 1941645) (lf 1941645)) (node (lf 16175194343) (lf 12819152934) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 8707854071681992327180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9150341744470226436112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120967257) (lf 9150548930943806783542) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 1004411581708681284) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 85766403620892) (lf 115461874925636) (lf 5301739535)) (node (lf 1107989974220062870) (lf 116558701887516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 1117024663211278448) (lf 1892547) (lf 1892547)) (node (lf 16980549869) (lf 91268592222216) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 6442999852) (lf 9002920942854914785348) (lf 1269787)) (node (lf 6912860231) (lf 783718700582027304) (lf 6912860231) (lf 6912860231)) (node (lf 9150666052579048063144) (lf 90166329114644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408145) (lf 8707610877302113878028) (lf 3408145) (lf 3408145))) (node (node (lf 1335331) (lf 107215269396544) (lf 1335331) (lf 1335331)) (node (lf 16174932113) (lf 963872580610506796) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 1099000915765919782) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342661) (lf 13288128532) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 134151559610406) (lf 11208417415)) (node (lf 1351139264859291660) (lf 8855220860888101011472) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003407855771) (lf 1116994970223116346) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955257345633878072) (lf 1062958370959122502) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 129755928952906) (lf 10035172900632860393480)) (node (lf 16845856947) (lf 9150404801462079504412) (lf 16845856947) (lf 16845856947)) (node (lf 7315693605) (lf 9298239996915272777818) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 129751499767816) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 864786796906020910) (lf 8707908158857985982556) (lf 18143888187405)) (node (lf 7046995977) (lf 954868685393625128) (lf 7046995977) (lf 7046995977)) (node (lf 16040943819) (lf 122609103093780) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 115458116829196) (lf 3195173) (lf 3195173))) (node (node (lf 15369314469) (lf 1135020368882270286) (lf 15369314469) (lf 15369314469)) (node (lf 133604958691475) (lf 1135020364117164076) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 13154115652) (lf 16577896691) (lf 16577896691)) (node (lf 3440975) (lf 990910671452045332) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3293533) (lf 115459727441956) (lf 286739)) (node (lf 1384489) (lf 1117012567442522202) (lf 1384489) (lf 1384489)) (node (lf 1098997070630109380) (lf 8855256906177794457646) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641320661) (lf 15839518828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403029131) (lf 107212047745040) (lf 801734195918815274) (lf 10403029131)) (node (lf 12550856883) (lf 1080980468466057232) (lf 12550856883) (lf 12550856883)) (node (lf 14832803997) (lf 9150566950839874437184) (lf 14832803997) (lf 14832803997)) (node (lf 16980599019) (lf 1044956066809110620) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 981877088682983464) (lf 7748515314347014651954) (lf 14161240211)) (node (lf 516155) (lf 963856088607408156) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 972852292678778888) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 738667307118788620) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 981884785264377910) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810635) (lf 981877084186689576) (lf 1810635) (lf 1810635)) (node (lf 16980517101) (lf 1004411579561197604) (lf 16980517101) (lf 16980517101)) (node (lf 3522863) (lf 8707745985290935238668) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 8707745998485074772004) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 7084252365015470014480) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804116164807) (lf 9150666020136072118318) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 122608834625592) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 981874338628845584) (lf 134152364916786) (lf 9887652997285959254020)) (node (lf 31339772796951) (lf 954855490448588828) (lf 31339772796951) (lf 31339772796951)) (node (lf 876645) (lf 9298239990318203011150) (lf 876645) (lf 876645)) (node (lf 14020102025499227553884) (lf 9126969352) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642899) (lf 107214597963820) (lf 1062964968028782648) (lf 14429642899)) (node (lf 680003) (lf 864783491727196200) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1004400582834143244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 8560027917512914272268) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 1080971125435793466) (lf 2214830097) (lf 2214830097)) (node (lf 61028197556295) (lf 1116988373152940076) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 11006148628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 765703199876530214) (lf 13221601413)) (node (lf 129204361715851) (lf 837748699420786704) (lf 129204361715851) (lf 129204361715851)) (node (lf 16711885013) (lf 864793389479493690) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 972885278027612228) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 819744752848519196) (lf 129755526299716) (lf 9731956875)) (node (lf 66524279136297) (lf 1080949679992438812) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 8855419057754612645974) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 8707610875103090622472) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 131948912074796) (lf 9003056050843736145988) (lf 10537361555)) (node (lf 963883583311200390) (lf 7084369471799921393704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 122606955347988) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178773) (lf 765688906225369100) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 1116994970222805036) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 93464864161834) (lf 16175194345) (lf 16175194345)) (node (lf 3260743) (lf 14764703764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1062940778772758566) (lf 1122313)) (node (lf 11142328850567594819598) (lf 819734303461523472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029609626) (lf 927847082797678656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1004421477716131914) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971768328) (lf 1080971123422527516) (lf 127557442535506) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 1135043453861691488) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 972852292208754696) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 116561320198190) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1477237858288304136) (lf 9298023796645367906344) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 15772246187) (lf 122610042732564) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 129751768203276) (lf 3326245) (lf 3326245))) (node (node (lf 56628540137479) (lf 14228414560) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043744303020015894674) (lf 136353669906476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 14966898758) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 7969741127546529169444) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 129753378816036) (lf 1204357)) (node (lf 31338833174537) (lf 131954482479200) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426915254355) (lf 8855301942174068244526) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662549) (lf 122607492333618) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624270987) (lf 837759150552727568) (lf 9002893906963499352106) (lf 13624270987)) (node (lf 16308986035) (lf 981863890047156240) (lf 16308986035) (lf 16308986035)) (node (lf 778331) (lf 1135012667535917120) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 630578715964833800) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891726479364) (lf 1080956277062172707) (lf 891820483057057848) (lf 1243008891726479364)) (node (lf 1564859) (lf 981870487116922908) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1099000913752653832) (lf 16040911047) (lf 16040911047)) (node (lf 8657838145) (lf 882782497342128140) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 1080971125167358006) (lf 1564833) (lf 1564833)) (node (lf 15906463941) (lf 1080956277062631464) (lf 15906463941) (lf 15906463941)) (node (lf 7584211051) (lf 972867685841567780) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 7748542315054057996300) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3260781) (lf 8707755005684329529380) (lf 2483101701)) (node (lf 1044928033423917192) (lf 9150287701274697891856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191327264458147414166) (lf 864791190456238134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 118753631862840) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940485) (lf 1080953530431176720) (lf 14093533240) (lf 9731940485)) (node (lf 65424633258023) (lf 8855193845887406506012) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 1117010369560117334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599021) (lf 1044909887320129544) (lf 16980599021) (lf 16980599021))) (node (node (lf 14563860617) (lf 107215269134380) (lf 1062970465587003448) (lf 14563860617)) (node (lf 1728707) (lf 981877083783659560) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 1004413776973873164) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 91268860657676) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 116561117970467) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 927841584031383596) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 1004418176765280294) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 1044925280483049492) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 11140530214) (lf 2617319431)) (node (lf 1053937981793255562) (lf 963849490866208784) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398212635) (lf 1080980471284629562) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 1062957271447494724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 864780749122306076) (lf 120959567364166) (lf 13892706443)) (node (lf 1405189058732695592) (lf 954858788983521308) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 8929278100447367282850) (lf 1135024762163822678) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 9127264264) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 138546786959395) (lf 8560280150977884684358) (lf 12550627475)) (node (lf 5973270597) (lf 8855256902879259574312) (lf 5973270597) (lf 5973270597)) (node (lf 7315742763) (lf 122607492284436) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 8560054939110678544396) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 116562058567758) (lf 1466531) (lf 1466531)) (node (lf 12470404365078690807826) (lf 963875879145439276) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952553) (lf 990885382885965866) (lf 17248952553) (lf 17248952553)) (node (lf 3490121) (lf 118753161838612) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 8707908129171172032550) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 954868683783012368) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 963886881375436864) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360920) (lf 1062972121162809418) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731940489) (lf 92361929850915) (lf 127557845188696) (lf 9731940489)) (node (lf 1581243) (lf 9298023790048298139676) (lf 1581243) (lf 1581243)) (node (lf 16443613413) (lf 738665112055087112) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 8117450172732132589576) (lf 2023663) (lf 2023663))) (node (node (lf 14832378013) (lf 107214061436974) (lf 14832378013) (lf 14832378013)) (node (lf 12175256455500754599946) (lf 9150512894450206359592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 129757338238996) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326247) (lf 7748434228663000907788) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 136353670520952) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510599237843) (lf 1117010363385823276) (lf 121510599237843) (lf 121510599237843)) (node (lf 16309182643) (lf 14094426194) (lf 16309182643) (lf 16309182643)) (node (lf 3342675) (lf 765702100364902436) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 909817289648832548) (lf 1204359)) (node (lf 57728185999397) (lf 138551552344160) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426781003799) (lf 963886880167477294) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205973) (lf 1004418177570586674) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7453250302387237781643) (lf 864770297789153296) (lf 11945836594) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 1116971880478933008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 981901280824475726) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 630578718380752904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 151734483853316) (lf 1116985077504344104) (lf 1044943972181000248) (lf 151734483853316)) (node (lf 1441187619047669792) (lf 1116978477548699676) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 1004393985764278284) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 6272631652368769122316) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 878307492936286266) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 9298239969427482083368) (lf 1941701) (lf 1941701)) (node (lf 7449927759) (lf 1062939679261450276) (lf 7449927759) (lf 7449927759)) (node (lf 3277113) (lf 8707809035685718540300) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 8560262117887677497380) (lf 4630618117)) (node (lf 1400875) (lf 7084306408210998558736) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 1080980471016194102) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 129749620613176) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 756694358065217564) (lf 15838576696) (lf 1171471)) (node (lf 135801968418983) (lf 819740897712635932) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 1135026967092887642) (lf 1876163) (lf 1876163)) (node (lf 17249050869) (lf 7969732104954111623176) (lf 17249050869) (lf 17249050869))) (node (node (lf 14496825494) (lf 117660831105068) (lf 8560181070686570725444) (lf 14496825494)) (node (lf 14295801989) (lf 1134999473395957800) (lf 14295801989) (lf 14295801989)) (node (lf 132506789388457) (lf 1044912086343999500) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260685) (lf 7305658327697637818380) (lf 3260685) (lf 3260685))) (node (node (lf 12953329821) (lf 963877535526600768) (lf 12953329821) (lf 12953329821)) (node (lf 16040714383) (lf 1080963973643681836) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 1004423674323501094) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 11408850964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 118758396592166) (lf 11208302727)) (node (lf 59926403964965) (lf 1116971880478507024) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357895706) (lf 8855401027962940342330) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 909835982755938374) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7600842263877932630150) (lf 116559172567068) (lf 115462277578826) (lf 7600842263877932630150)) (node (lf 11585104751532957909018) (lf 9150368772665060474908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258181) (lf 1080983764853325914) (lf 7047258181) (lf 7047258181)) (node (lf 974943) (lf 115457848393736) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 819750800632234030) (lf 8560280153176907939914) (lf 14698373275)) (node (lf 5973270537) (lf 954865386858692648) (lf 5973270537) (lf 5973270537)) (node (lf 16040960235) (lf 122608700391444) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 9395699724) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 113262784675918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605092925651) (lf 1116998268757737516) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 12819251250) (lf 7852679251) (lf 7852679251)) (node (lf 3260747) (lf 909834881834975252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11342520453) (lf 89619861889040) (lf 108863060230186) (lf 11342520453)) (node (lf 1071961176664227982) (lf 8855301925681393827856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567305453124927516) (lf 1117009268706312256) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153058410315186392) (lf 1044950569250971730) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1204243) (lf 819747502097350696) (lf 129757136912476) (lf 1204243)) (node (lf 2072763) (lf 8855364982673246896156) (lf 2072763) (lf 2072763)) (node (lf 16443547813) (lf 12818907144) (lf 16443547813) (lf 16443547813)) (node (lf 1958079) (lf 8560181037701221892104) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1135002774548742190) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 116559507619880) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 12819136548) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326251) (lf 891789696731381772) (lf 3326251) (lf 3326251))) (node (node (lf 127005875314855) (lf 117660831187030) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704470319301) (lf 1117012562409111596) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867109) (lf 14967046232) (lf 68727597867109) (lf 68727597867109)) (node (lf 3490135) (lf 8117333094534983532580) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 107763145932836) (lf 548869)) (node (lf 8486285992611741450374) (lf 119857706958938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9003002018649834406084) (lf 1117024657037197356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407238955417700) (lf 15571083368) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 127554758180906) (lf 5033271307)) (node (lf 11289668611578869858322) (lf 963886878154211344) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832853149) (lf 9298122889031309770816) (lf 14832853149) (lf 14832853149)) (node (lf 8255332411) (lf 1004423677678944344) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 927848736896958504) (lf 972875381952938034) (lf 12013723795)) (node (lf 2072733) (lf 1117009266290393116) (lf 2072733) (lf 2072733)) (node (lf 7047274535) (lf 1004411577682149384) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 8707854069482969071624) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 878307492667850806) (lf 188431) (lf 188431)) (node (lf 15772246155) (lf 8855401018067335692328) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 882795693293994020) (lf 16980484331) (lf 16980484331)) (node (lf 3408175) (lf 7305793435686459179020) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3309923) (lf 7305793448880598712356) (lf 1597579)) (node (lf 10920940896786378424328) (lf 1135043458626453624) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135804250415315) (lf 963865984212058158) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 107758515421240) (lf 16980549845) (lf 16980549845))) (node (node (lf 24740957888517) (lf 116561319952400) (lf 120958225186866) (lf 24740957888517)) (node (lf 16376021156) (lf 6715371533333206204444) (lf 16376021156) (lf 16376021156)) (node (lf 12987084341976450695200) (lf 981897974907617358) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 8559919828922833928200) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1499287) (lf 95662008287276) (lf 972892974139195448) (lf 1499287)) (node (lf 565315) (lf 783718697226567720) (lf 565315) (lf 565315)) (node (lf 62129454227497) (lf 9396019212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 102265520914490) (lf 1564815) (lf 1564815)) (node (lf 15906414733) (lf 927837185984806956) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 1004400584578973734) (lf 16175194319) (lf 16175194319)) (node (lf 3473723) (lf 8707908114877520871436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 9003074047650059616292) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 9297915697060171284496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136903762043093) (lf 1116992771199860790) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 107212853051420) (lf 118760409858116) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 963856087935975452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 1135039061720793200) (lf 1892515) (lf 1892515)) (node (lf 16980549853) (lf 747672308692598792) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 13087014956) (lf 8560262135479863541828) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 8855220874082240544808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 122606552645652) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457297) (lf 9002758782482003574796) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 1080969474624847936) (lf 303139) (lf 303139)) (node (lf 1974417) (lf 981886979388424236) (lf 1974417) (lf 1974417)) (node (lf 1657395039200706664) (lf 12819185706) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162439) (lf 13556596756) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 8707664934791293583398) (lf 13355901063)) (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 9150666026733141884986) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 1099000917913403462) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224988445433233416) (lf 89620667432988) (lf 134153975529546) (lf 1224988445433233416)) (node (lf 12550758555) (lf 7600923335263932383260) (lf 12550758555) (lf 12550758555)) (node (lf 7852564549) (lf 9298276025712291807322) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 134149546344456) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 878307492130979886) (lf 9003074085033454960744) (lf 51129237020685)) (node (lf 7047159817) (lf 864783493874843688) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 115455096930324) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 118756651761676) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 117661972848726) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410953375891) (lf 117661971955756) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 14966882372) (lf 16846332147) (lf 16846332147)) (node (lf 3457359) (lf 1062977062656868372) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1135026963804553306) (lf 31338833174565) (lf 31338833174565)) (node (lf 1098999269653364932) (lf 954868685796278318) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114419) (lf 16375513151) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 1062942977796014122) (lf 11476770955)) (node (lf 12282388627) (lf 1117009265485086736) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 9298140903429819285568) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 1062970465587028060) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 981891932425502760) (lf 8707746006181656166450) (lf 14161436819)) (node (lf 516151) (lf 8855401011470265925660) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 990866691188293640) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 747674506507747340) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 981891933365026870) (lf 1319067) (lf 1319067)) (node (lf 1941707) (lf 8855419032465845207080) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 909817291058266148) (lf 16980484325) (lf 16980484325)) (node (lf 3162419) (lf 7969885229540465754124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3260777) (lf 9002893903664964468772) (lf 1089541)) (node (lf 128104447385737) (lf 8043483056850111528976) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211661586583) (lf 9298239972726016966702) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 111057050353720) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887652997286160605188) (lf 981891930814890000) (lf 13153894456) (lf 9887652997286160605188)) (node (lf 31339772698647) (lf 7895963154052764991516) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 981902380738756694) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 882780298318872584) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 102265520603180) (lf 1044953867785797688) (lf 12282159239)) (node (lf 1614019) (lf 927833887449907240) (lf 1614019) (lf 1614019)) (node (lf 7584161833) (lf 122604942196748) (lf 7584161833) (lf 7584161833)) (node (lf 3293443) (lf 8707601870102859120652) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 1135009371618508858) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 1135002771930857516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 1004411579695415334) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 90163711868948) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 8560054953404329705510) (lf 13221798021)) (node (lf 129205167022219) (lf 864770297587662864) (lf 129205167022219) (lf 129205167022219)) (node (lf 136354006221012) (lf 8043708259921224646714) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528440393785) (lf 1004421477313478724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 134153572876356) (lf 9731956871)) (node (lf 66524816023593) (lf 1116978477548273692) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 9150566962934502342742) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 93467615510536) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 131954482479148) (lf 9003074065242245660740) (lf 10537361547)) (node (lf 1035941177349128326) (lf 954863187835404328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 1564692) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 7231889365801174908940) (lf 3195157) (lf 3195157))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 50033618214931) (lf 1135009369000722476) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419347177) (lf 882798991828877354) (lf 141303419347177) (lf 141303419347177)) (node (lf 3375433) (lf 15570108436) (lf 3375433) (lf 3375433)))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 8707809049979369701414) (lf 22541129293831)) (node (lf 96218744414351) (lf 9150404794865009737744) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 8855365002464456196160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 990902975072010314) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 79724190736521) (lf 1116999920441557020) (lf 129756465823826) (lf 79724190736521)) (node (lf 138001260109995) (lf 864776896805077020) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 9298276037806919712880) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 1044909887320424456) (lf 2056431) (lf 2056431))) (node (node (lf 10537361549) (lf 981880387217866798) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 954876381975134248) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 120952655151124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 134149814779916) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952419553314) (lf 14228676704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929188018558074372242) (lf 138552693194796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 13557555274) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 8117315080136474017828) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 134151425392676) (lf 1335429)) (node (lf 57728185999399) (lf 136350381572192) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426915254343) (lf 9150449847353957941294) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 882803389875388466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 878304191582781456) (lf 8707755008982864412714) (lf 11476885643)) (node (lf 16308920467) (lf 8855419019271705673744) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 9150666030031676768320) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 6051162634893771505672) (lf 16846250203) (lf 16846250203))) (node (node (lf 151734483853330) (lf 1080956280485314600) (lf 1044942872669356088) (lf 151734483853330)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 76972189450252) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 1044912086343385100) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 1135007172595253302) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 1116985074618466344) (lf 13624713357) (lf 13624713357)) (node (lf 7584211047) (lf 990882084351082532) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 8707773006888699510796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 8560199067492894195748) (lf 4630585349)) (node (lf 1044928033423917192) (lf 9297861653864642740240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9076798002144061571222) (lf 9150449851752004452406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 120952655151160) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537279629) (lf 1080971122617221136) (lf 14496235576) (lf 10537279629)) (node (lf 65424633159703) (lf 9150341751067296202780) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 119860995293274) (lf 1892581) (lf 1892581)) (node (lf 16980599005) (lf 1062924286098046984) (lf 16980599005) (lf 16980599005))) (node (node (lf 14563942537) (lf 113260637044780) (lf 1062977062656868408) (lf 14563942537)) (node (lf 1613893) (lf 92365419544616) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1004418175020449804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 6567788564747913576460) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 116561118781504) (lf 6510092321) (lf 6510092321)) (node (lf 13893197967) (lf 116560446799916) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 972868785353195558) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 11140382740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 107763280150566) (lf 4765048839)) (node (lf 1053944578863022218) (lf 981863889644126224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357961290) (lf 1117009268303659066) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 1062972120760156228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 127556637229126) (lf 11745222791)) (node (lf 1531963) (lf 7895990175650529263644) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 107761266884616) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 138549404860460) (lf 9003002008747719229510) (lf 14698111123)) (node (lf 7047012421) (lf 9150404808059149271080) (lf 7047012421) (lf 7047012421)) (node (lf 7449960523) (lf 6375800852) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 8707628891700623392780) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 981897979403911246) (lf 1351717) (lf 1351717)) (node (lf 12470512451469747699730) (lf 981890277923356716) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153054011731837160) (lf 1062942977796333610) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3162443) (lf 120952453529620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 3473791) (lf 97867943788586) (lf 9731907719)) (node (lf 855780147877691534) (lf 7896071233846752313360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718605853) (lf 981901279884951616) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 1099000918181838922) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 92369915838504) (lf 129756868477016) (lf 10805715085)) (node (lf 12953542813) (lf 954876381169827868) (lf 12953542813) (lf 12953542813)) (node (lf 15906676933) (lf 1004392885984198664) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 8560172030501967134728) (lf 2023647) (lf 2023647))) (node (node (lf 14832345229) (lf 1080959579020197934) (lf 14832345229) (lf 14832345229)) (node (lf 12175328513094792527882) (lf 9298086847040151207976) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 134155384815636) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424553) (lf 7969795157547918180364) (lf 3424553) (lf 3424553))) (node (node (lf 96218610196615) (lf 138552693776508) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530437) (lf 1135024762163740716) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 14966997074) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359063) (lf 7231889378995314442276) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 972867685371543588) (lf 1335431)) (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 103366625961301253300994070) (lf 116559910273070) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114405) (lf 990889780932476978) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 878307490117713936) (lf 107764085456946) (lf 1155085)) (node (lf 1466533) (lf 9150666003643397701648) (lf 1466533) (lf 1466533)) (node (lf 1827023) (lf 116562057756750) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 7231754255613330292744) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 1062958370958917688) (lf 1237015)) (node (lf 11806492703664705568800) (lf 1134992876326617116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 860280996711710732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 90169349013516) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 927848738104918074) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 9298275998224501112872) (lf 1613965) (lf 1613965)) (node (lf 7449927727) (lf 1062972118612672548) (lf 7449927727) (lf 7449927727)) (node (lf 3326265) (lf 9002956940865608237068) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 8560280132286187012132) (lf 2483200005)) (node (lf 32438747504683) (lf 954855489643282448) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510288983) (lf 1117009268035223606) (lf 6510288983) (lf 6510288983)) (node (lf 16712130743) (lf 129757338239032) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 878294296783290396) (lf 16375513144) (lf 1140973579)) (node (lf 855784546461073558) (lf 837755296490553372) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 131955623329888) (lf 1876131) (lf 1876131)) (node (lf 17249050861) (lf 8117306057544056471560) (lf 17249050861) (lf 17249050861))) (node (node (lf 14496743560) (lf 119857706909740) (lf 9002902928456405270596) (lf 14496743560)) (node (lf 1026937276495052932) (lf 6715398561528040243240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 1062926485121916940) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 7748380185467472363532) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 981890282822516800) (lf 1319057) (lf 1319057)) (node (lf 8781650092016033906830) (lf 1116992771199516716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 1044926379995160614) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 11945787412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 120957419880486) (lf 13355786375)) (node (lf 59926403964941) (lf 1134986279256424464) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139083) (lf 8855419042361449857082) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950812216) (lf 1004418178912763974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 116561320050716) (lf 118760812511306) (lf 1187857)) (node (lf 11585104751532957843482) (lf 9297942725255005323292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 1117012562409160794) (lf 7047258149) (lf 7047258149)) (node (lf 909407) (lf 118756383326216) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 8117540285406610391122) (lf 8043618171440365453450)) (node (lf 7047012361) (lf 837761896110571560) (lf 7047012361) (lf 7047012361)) (node (lf 16846266603) (lf 108858027065364) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 107761535320076) (lf 3359007) (lf 3359007))) (node (node (lf 10773348921001831055364) (lf 1080977171206242382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211795902611) (lf 116562057609260) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 1564728) (lf 7852679219) (lf 7852679219)) (node (lf 3293515) (lf 1044942872669356052) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11342585993) (lf 10939293740) (lf 111062083518506) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853205) (lf 1135023667215827008) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410180968664) (lf 1062964968028889170) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1543675923) (lf 878301994170105896) (lf 134155183489116) (lf 1543675923)) (node (lf 16980074653) (lf 9298086840443081441308) (lf 16980074653) (lf 16980074653)) (node (lf 15369543845) (lf 9127583752) (lf 15369543845) (lf 15369543845)) (node (lf 9445859000902036996286) (lf 8117477194329896861704) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1135014320159031342) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 1080980470076669992) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590572) (lf 11006631972) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375405) (lf 972854491232010252) (lf 3375405) (lf 3375405))) (node (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510599237829) (lf 1135026961187029036) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724936103172250681444) (lf 14765514844) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539287) (lf 8560054952304818077732) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p35693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc007472b8e56003a392c725001d49de1d9838885b70c3416d42dd861a0b7216fc30d05bd116e24a845a8843125c210441f892e107a211c49708450ec624c83b086eb0cac1ba437986560de21b9c32b06e50f6619683d8894b124c25244a189261282251c4930945498e0db9262a4bf08a492f433f865e0cfa91fc1d1247d489e24e9226a48b06d490651698e2a45a28ffc5f523fd46e619391b8a38313948e051e7861a479a8d0c319234109e618c827884ff0c6413f43bf893e0efa128c1d304a109560e9825484a7074c12944678936119a1c4c33307110b0618b82c0858b0c5c16242c7862e0b1a1f5c33507d50bce18a82f284130744104420583a20812105c1d10415095e0e98256a2e3024c8b843f3866a0fca1f6c33507d9080e0e8820286a30cc41a8443b893a10ea21cc49d087110de24e8436857f0c5c15f42c3862e0b0a14ec1d5053909660e98258869f0cc41a7434b86620d2a1a6c33106990fc619a83f0886712742194435893a10d2237c49b08dd11ae24d846a88d3126c234446d893611b21a9c33106a548f619a923ca45f074c91744d389a649128d8c49d236146fe18b91be84f7080c104851704f51d4e408875302311dde42c87768ffb20743fe479790b21e5a93ac5a90bad49ce90e884ea4e3146c2898676a4df160c2c484d484eb1bfc13a81a886a701a428e8352a4db0754348868b053949ae06b80d3005949a600c84bd03cd499e2628021040d499618b863f024e0b0a931c4930e2a12921f7c33507dd498618c80d12341497e0e78047247e12dc0f3525d828e05aa92dc15b019a06a23aec7bb0eb9491e0db9246a4b306fc09c44a9892612a219fc049067d495e24e844ea4ab144c2a452538b4a168c26a5251862e049c15f524f902e215e42c88568a8b144c2a2524d89fe485a925c6e50dda1b2a1f7c5f507dd492624e917b247e191421c43ef821e0fba923c4930e2a12948f49176a48b131401082089053063c0cc81388efb155404284b5048a20a43d6877ca487065c0d28138a48348ec91fc05d041148f624d849d07d548ee28d85170dfd0a260e68288a47306e409c51e38e32478a91bc33507dd48d60df8140a467049c1625231866214441a7519783a2144c1024785a32e1e122f0c0c304d9142628485e1056a12d40f98735105148be2b6809b04ad09f618c827ca45b09e48a9c5b10b5a13528a3c1cb010a091a89cd153228e0d7c89c477984be1de28a9c36506b2454a915c6ed0dc619f2913c129086d4636195855b231a489a914c03d2449489e0e58089048d489627183388ef3138c2aa83270396021401e82470ef20ce23e1c8110f85488e0c7819902814886081803f2366487e8d48118a43b20443a9521b864e059c8dc91dd24331f143aac7ad0ea9485e02781e6a42b1304261869ca42712e425d869ca2f714748bd52118b360c44061826a86431c1c18581b70641483e2cd85770b8548362498711094d482e2728555039602148e0824523261d8a904c5df0202046414492078f1e1d32902d1f10e2e1bfa901c08904891e3e430878ea403480427484e5229d480681684e1205d050e803821120ad04fe09f8191028547fe08783f2a3fb13cc0f35169861645a28fdc04b03cd47e63d791f790e61e128fac8150eaf21a43ab51f3825205028f8c68d0d1613520f3c1cf03cd081e0e88206a2f707448bd432386260c8a8f7c14908b947b62cd85c4a3d7124c0db9169094e47a63db881b903a206a8f3c68902960b728f2c3150d32478e2d186fea3c3126c18a869b0dfd477e06881c301f5473e25a91cf0afd4776080811aa3b7137c0ef51d981ea020233fc6910dfd19ee33f86e50cf5475e38c86caa3ab20cc3b351d3843e07728e8c6a50afd473e4188861104147363528606a383071c01d91c0a397154c2bd51c9838204f28e3c1b90279471617381a8a38715fc8dec7bf1067214c41940f382e603cc05d4779a37a1de2396c72d109a181a8e0c26103c146fe324813305851f5e3eb91bd90c21ef28ddc7d710c21d8a8dcc4e700820ce28dbc5cf0b921bfa8dac103023546ce27481e0a36319240998436a35f06c40c684a50ebe21cc40951ad865a177408183d8a357046c8d4c7690ea320ec3a851a78fae218439c51a58cce19b437f51a38326064413e86f5058946862d4827c8b03023c05d457d8cd619cc37f44ad8b0212b42be519f8aa615fa8cec78f10c2212a8cdc31904f5464624f85b3077d001e003800323211dd609381388e6b1cd43ba51998dc21714438919790e620f28cac84b0f8f21843eb47278e4e1f1a8c9c8610ef120ae09481a88f3f1cd43cf47998f320b4a3f8c72d0fe11ca6394882a8f931ca43e451918aa60dda8c7c7db10a61fba3b8c77110c61e428c6c3770e621dea8c5c57f23131f5c43088308fbf218c3b84277863209da398c7310fbd1dbe430876ea30f0cbc19f518581da460e40c8747908a1d1a098c12d026200b28c0c12f025600b28bfc125024600b28bec0c301d545ee0348208a2f31e844398864a2ef0c2c1905175814a038a844cf4904c242228b9cf1f202a097c7f9517183a209bc128516f84c23dba8b6c4db0caa17fa77cc35706ca0d8477c41dd838e07728b5c06100ca06a2786d16b22da00c401a8f0ca2db45ac755803b1d2945ae0198039007e3a5a8b4c1b7063d) (ReplayFast.packedGroup 6 0x15ac12b53898d061ab29c3c12b057d4e163f38818a70705340bc5381825210e29bfc4a525021aaa60dc0c50186306a9bec23d25214a0e3839282a6f749ac13e5379866a0ccc234536581b609f2987c23f24224d9416f5221891a06640928123259a4c3c9105377870a4dd60ad846ca6e704fc03e917f02794c5698a87e4a6e3048431b9232a6df055c0d4536d889210e2630c6850d0631829b5c32326c71b94373936290df21bc0b6536988fe4b229b3c75b0f514d963d18786a6c707d413e81a105891dee90e877aa6c314740348350a523036c948535f8e821f129aed28109494d6e28c8350a5ab1a3c96a5359824e04f29abc1b725614bb612a82510ada4bb2401c80310294d568bb816d26a71d6c3db5351818a03a29a7c12908754d360a6814f00594d2e41e85c2a69314bc039928ca677166c0618813103247dc3a3884324224cec07453478e8220e29a2d32524894d0e38492f4a683190437f43af8b420eba99fc5ef0dfd4cf62d0826aa677097c2e153398e521d9299bc7b7103612a299ac03d01594cce1ed846b0dda10da998c7250ec60782916c0c30b3648b2997c70922ed4cb63e8836aa65706b42cf9326a653030c074532788f21c1c25353259032210c3a3881323ee030c2cd91ed0bc208640755323828e1a1416f53218ac6094a98fc4fb230d20ae24e882aa63b1c2498dd1770d5a21343d853198fa6206298bc23f05bd4c563fc8422a627054c96a5311a546170a987c0b902f14bbe38992eea61b09dc13e85ad04ad4c2e8c184a8a61347dc3a1530780fe06fc97e9305834204e2981c0cb07614c0623c92b6a5ff1a6c23752b78362029492292b71032060c3a380e8a3c710fc1a186358c6e0484211459f8d0a051c18684790e0e06c42498813102a1e843ab884d05be0b740b5816d0d5a1aac8f180850aaa177c080857b1062464c3c78761048a0a2431a859f10454bf603f81bf01f54bee09382c2a5f303141d8835f0b894bde06192f5a2ee4b0407452f38d2a055414d82f2a5e3166c977d2c71092170a976c15d08d921be3ae886ea5d7052c34482dea5d3084407152e782da1d6407452e580ba081a971c37d08d14a0e94184a6a5c3144c10352dfa58245da96ec15308d94b6e03980eaa5b3052423b92d78d06117296ac37d08d94b4e3628410a5a3139413091c1259f47542bf52b783624ada966c1b902f14b2e1c0809ca53f1a148d1859b047e20f48fb87a1253e09aa964c37d0b8f057434d846c8b83171c36885c0a58f06bc962c71322ed4b0e8bb80eb25831d243db52bf81a2466a95ec71522ed4aee2c786230d954ae60b38fcea56f491495ad1f502d94ace0689292a5631c548bb91e9094d4abe2778548a55b210c2e252ab828e05b2954c68f08d94a9e2cc834307614a96366917690931ee442452a3a52e12a2950c34306d54a7e0c182dea53b496c040529b8b32171294cc4a7252f206c4235295a44a03aa949c5a923354a462d9919aa51f1684136528d81d648942e247598e8e1d62945c4f324a94a263f887c0a50f1a0c22d5285894a4a0e3569281909a205293fd24524fb460c075527b8432404a3bcd0bd20f242bc3bc8f5ca4f3208c40941bd837a0c8a92dc05900b606a2924c72f0ebd49060e08322a30b46149225233831a209a916c0e90b8648963a58848a44302cc01648538d06214a90dc0c501d5483e38384790949482e74d8ee504be3b3a904cf6b2202097c84352038b5209e28f7c7ab103d47ae11e82dea3c71aac27086ac84eb0c6413a477d83961df28d7c493235d09ee0e8827aa3b70c5c9194509839214228e8c319245947360e89240839b073490451b383a249228d1c705241d463627091cca2eb13848e8487b861647aa43cc1ad22e921de24d925a90eb1a348f14873811246322f0c3110bc121a60e3922090cf0c9c912486384c2482a430c041243521662ad920290a712548f74845832a468a40ec03f236520460e391da81e701140794805808a4762143c1cd050d07660e381d884d70c4413542478396091a122c1cb04890dee195837a8f7706cc8be44a78926129a15cc30f057107ce0e481f283df07240f741f1839207c2136c31104d909a6188826886ef0cac1bb41df838e077a0edc1c703b507860e381e085170734145431f86160c7a18ec30b06390ce6193833887af0cb41eb434786520d1a1e9c32d07a50f5619683d488b3125422c445d892a11721d7c499075d115e24a84568f731eec3dc47ab8f761eaa3c6c7bb0f191d2e3dd874a831b20740c6475b903a1d6a3f4c81d0fd11f5640e88048e9320743a447ad903a1f52007c7ad001d1db63d6876c8e831eb43a0472f90221cba406c81110191cfe408873e8fe720443f94843908a210a3f3c8450fcd1f4e42287d28f1321143c44781908a1e023fcc8590ff11f4642c87d0909b21a4433480390d2200a3d1c8690f45208e43988228e6721cc399480190e620023fbc8730fed1f8e43987e28f4321cc3d0479590e61e5241dc83b1099202e41d880a8f3b20ec3ce480990a620223edc8530fb51cee429873a8f37218c3cd476190c21d82392c8610e491fae43087ea8dc321dc370487190f61b82413c8790dc1209643a86e0904721c437044b5904a12d2410c82309691d8641084b48ebf209c25a418d8ec20632399c75f0319003e399800e8e5f)) (q (ReplayFast.packedGroup 6 0x38146d29449287237a41af8cfca8b33694a1a8de31c12371c1d3825b1a49515e2f49236a8ab13bc2019186a8a7040c08c5451862e369418c9197045a505212cc4c904b1513e3388542a89b17442a1544b8022079aa1ac315062e0c64129943504a1512611493ea987f0b2461f54478416017411d5339a67214caa22c6f3062a1bf418b8319288a13042b7820b00360942a22c315063209741298dc6a8874fd48c654418ab60ddaa12c4db284950fe27481dea87b1264065818ca8770404a0154258bbe5092a1cc317063250de28e8069041550d6260801b041550ce27281e123aa467a9dac087276a02b29a9d35302d550c60439422a85f1094a16c05f06a150ae044855b06f150a604380aca84f1f0c19c54258ca61812a11c76b0e7e02b2a10c76910761802a0fc5e90c55507601f8118a8370c5418b9419821e17d414e473b8e7602a2a0bc4e50af550560d181950271504e18a8319280d504602784ff230d503e18a831926411d4e2ef8101281e0a243a98792a81f0b34a06c11924e618129a3d3470159502e04280ac8e771cec3b3540989e2461aa03c08f04a1501601f9403823246a44085401820613a49ffc03f023246a40ef53fd884a4fee2888350a7f313ec201833ea7ef078430293f590761da29f9c4fb067d4fc62ef8604a7df13c419f53eda306477a9f5c31706324fa602e8202a7cf0c343428822a7cb1c4c97ac1b325e90fa6261834f07d14f8e0e981d104f10fa61f4843aa7c31c8492053df8e3a15042eb533f8be64cfa9eec6850d590a5e14b81110bd20a9a9edc03f03b14f6631884430cb94f5e39293d58e9a04621d7c0cb075d1fee37286f50bad1f9e06287fb0fee1f9c40983b10da2477a9e3c15d0d3611aa9e1c7170c3219e29bfc70726fd033e06680cf0059053e0a7814d277f01ec03b802ca5834b0418f53b9828e4d4634282dca6971c1c23984a6a56b1c548ef529b836a4d428efc1b50951338e31b812105712bf611f93228387070c0688afd2771336623c816c98c3435c1ac90ca8dc3210c3704c5d88f22e0a57ecafd03a6023c62e81c301a2318419186e505ea095c26084cb19b2338c0088c5899df086c8094ce38eea082266cc04500ba319491f4cd7995a42f2666c71f064532b680a821d2201319e76a90bb043e4012632d181005a0a3c1614c6185ea4c3262ec1c315fa023c17a825700fe132c0e980b518b345fc09c4bff88ee330a5e3c1b1029211d4588d2b509492c3e0d8934a95fb034497e8223838603448ef93b906060c4c9e087010dca1b8c37386e90e3e1c8413e854b04460c0417a8b1100ba08f403d8afd161e06a40938129026a048c91f925f096e13042618591053a0a9c2fc8bff19d233b46018577178d2ffe5ff8c01166e2fc45dd852b08860b348974bffa7a62ffc627865b18a33dac1309012989f3d74130900497ff440432d90bc978f31946768b1d0d0a051c16f91790d51088e8ef93c101a21b9c13e81c32772088c588c31303861ba49e4833500ba1b8c37281d306020bd45e3807b005a4ddc43b847f0252049c5889236978f4f2402e8b0f035204a409383f31623130c91f42238786477c9e0871f0e42152c06886e704fa017437486e30dca1c040e193b906060c4c03d830105ea2bf458781a90252017458781a9024e48fc26084b70b22497c09a81e91622088c9e98bc397862ffc23a8ad0978711cc23c8ac8961f025c12b815f0982042c97d820895fb48bc0e9846f012e055c12b84cb0059088e2508815109a204c3d088170fa208f4036822317862f1c1b58b0f0686313c356857718a24f0c57e4c4f8d0a1a0c6274b0f961e1a143418c58961f1ab42bb8c5d199a335c5874bc7978e1ab42bb93c70a62319c6718cd716412f1e630852b277d2f0e2508815109a204c3d088170ff21f4411e806d195a2f0c8f1834306d20cdc66c86850d062f1a66cd22f047a1aac35685f90ae20ea4248840d026a06a40a2809705be057c5d8828f25f52f0e5619323178532b65e29323158d088e40b87d1195a088c59e8c0b17ee2f9429692a0995b204c3d088170fa24f1c6778cd9195a14c49504223844614bc5bbc52b173d088e40b87d106d6088c5bb83431715088e40c8843102e1ddc11185c104c23daa66dc52d2535335e0a482de962348bc21e9359247e130412b809708de2c44667c445087e333c2398cda9623111421f8b1119ae336c6308bf5036215dc94153d3a01e43dc1308f66a7a3403c10e90f4a79f04cc21d53cd8d064a0a8b7d01722de44129e5c6310cbd4f26086810903514f1e5b08b9d26462ad29e2c52f06d54f0e0a382dea783070c19153bf8d0a1a0c62f53bd83864eee3908322a773466c3738322a76f3b941ac90d8a76b11dc1bc53b3862a05440d453b18e2215dc9d7c68308e61ab295ec1b70f5e4af29d6c25b1af94eae0a792cb81aa4b2a975c23f25d54ea62a18236a74f0b7c9d09176a74b08fc344814b257a4e8e16f93a18f461ec29cfc56304a91dfe2cd823f04ca1dfc3c091f70f6a09ac0bf92c4a3f347e4135539d836e4af29cdc23f04ca1dfc3c091f70f6a09ac3689176a733029478f53678d124c3a9a5c1470d1211d416f936702d91536411934a8a97152c25b854ca72f03140d69395a64e4e4e8c180e8a723011405d538f87b610da9c6c05503e54d962d99364a717) (q (ReplayFast.packedGroup 6 0x36f608193fe99f733ec6de8de69b8753045814dbd880654326cccd1b02ce36626dcc4c104a536a6114808089570d4c2558da89b63114ca5a93b4895737b46da8d791b7212ac8ff840307fe37146de84db0bba0e7c68e838b073a36c46e18553001947fea868d791b721ba424e86f70a4219dc2274ded9af236e41a9923d1b530d5c6d64d7986b60d4a586c477161933ee1ab8353a80635e41a984dd29de013c26b918706a6136ca8884dd2a5e53ba1a9d513065e5454a8891ff1aa60d4c6f68cfb0066046490e884f0c0a19546d45515aa265454a97cded034a065c201813aaa2b500c6bc94112a2737b467d836529dd35e624e849f1af1500e6a98ded19f6087c1a98035280553be24e849f2a25531e1fc94c686a7040c080951529de17d41a9551fa3525072a8cd1ab03c1545624e849b01fa040c1f994eea3ff127424d85dd0bbe53bc8ff8352a7eb466c1054353893a127c1a94da7a7ea077a1a9ce1b06a6369a255c1a5032e12ac09e54ef893a127c6da83531cbd12ae921952f29c21414a798e5f2a32545408185071b5212ac29081190ea248743e0884f2a3e5444a99840329dd547e25584b128a153be37486f727e653baa8ad515007e547aa8ac5070a0a53cc6d78d53045201049269514aa5f141c2828503034a1bdc16195192a5e36bca98803f0066547c6838229247d54be281952eaa670ce4a8a5531aa32069437b82c30a0a141c281924329e636bc70d923f041a08a4a1d951e99f7127424f8d0706a633eaa97c49d093e0d2a6d4c49d093e38b41a98da8aa3f127424f951eaa5b0e9c6c44e4f811e095269ac35b06ae393a691cd2329ce34d28c2c1b52309339673a84531d012c8e6728b22aa570feca6345ff8d4a17fa672cce508ea33aa6e4d4e71b913766130825b1bb154a627f833e9bdb53cc6f6552786724d7c05655258f8e529aa91c1610d3e12428e9c4df23a554862b18256aa3f141c2828d799af20d4c6c6551d836e1c5418f91e924c50f4639283d10ec1546e2db83c8aa33127424f85070a0a352c1a98d60aa2f32ec6608475160d48f624e849b07ee48f2985c015230d1d7e06281b50e634c2c075400d88a60cac9da87dd0e621fc43af800d07b1545624e849f0a0e1414a89cdad06a63912a88c49d093e37141a98e66aa1f158c2c8550d89f60cfc921550b89be00ec0f05509843a2042a83c4532929541612f940b26be219a412c65d10ae2092585c5dd29ba46d257cc45315f20d0c585472b8e561f6ca535503a49e198aa80c5df0c0d53fe3eb8866a9fb154c3f787f10fb61f041bc800310cd53ee020810329f351bc43354f78aa6114c1b9523d87da48f400a84bb230d53d61fe94c6a9e7127424f94c2a9e31cb43e054ef8cee495aa76c0ad0e7a1d4408e54eb87ee0cfaa1cc25f287153a626483f29613126c5848cbd08ea330aa73c49b093e539604d856d0711486601c8103065a4864914545f8082517aa71c01b0175538624e849b2989518e0219462a9bf0464a6ed2730c0d536e16182c5052253660fe84d4a67b032c99e54d7a98a103aa6ac1b129a7532c25354d18b1a175a90cd219022947e606585a123f1533e956831ea99b1c4492294cba52e1712956d2ad0f69532624e849b01fa040c0808d371a5a17d41f954c78bd248f2a62c33523fd530e02f834ca9832c24580c47316014c6e3848683263552fe2a9946589c65192a5ec3fd067d52ee38e867c8cff1c6433f52078202177c08c9207051552e69e483f9246d07c602b81f0a96f098440e54b589660f62a59c2e1245d52c68d591c0a95f1f84a56c755022952ae3b691c0a95309542608206a94f021c2a98376a28f155412f9146a8db51b43fa54a5a43e47029e7c649279d462e043855323160ddaa51d289067152863b587c3293f010ca4ec4eb067151de38a84a6a8c3378c6be84eb0086509c27594608ee313a42ef81df05121e3c3b141efa8ee1d8c0ef84af09560a243b881eea8ef1dbc3c79476a9374b3c0ef5499835e4d52a4ac1052929525e275804303c152462758043292152562f183d8a9270aac1695491a84e0782a47c5550afd52363dc885ea9171c3c18f54898236521e3a887c106715216273804129061f1419c5483820251b2a40c4b928ff1324315547d88a60f62a3dd20705114d0e0d99342a8f31444a17547783de51d62588288a8e7189c1844e599cb251c614f8d7ca8df1f14a36c755023151ae392874ca8d3212c30054678082040ca2fc1190ea21f048dc4e59a8be13ac27482a11cb15186021946103bd51660219458a8c3518468f5465867246f42bd545f9bbe378c68f804328bd518ea1381dca89b13b4a265461841e377aa2fc20f28b3509c0ef54518caa1812a24c29d0bb21812a13d4270ed5511613081dca87315548ba53b5810e114c1bc4de983b636968ea857a9a3f37a41cf8d1f28a251246d2820d043e50e268fd4511a3e517ca2484df03ba1d8c3b587670f8e1cfc41994451a3e37a4a2f944928a2137c692838b073637bc6ff919f0aa64ed2a22ce09073a37a268fcde9066e51246d29459288a347aa2ccda5286a512412d8dc6a8734fac67e4de99bc651446d2943906ae37a268fcda5286a512468f825d28b151161d38397288a5162a2fd4490076010c692839f1bc551760808118a8b7021c1bb5451a8a23812a24d4511afa) (ReplayFast.packedGroup 6 0x188e3118e86ac731bf437786fb0dce58e28aad15506b24522b22c6fd0df6590e046808b035156fe02680ba84e71bf437d827104e656fa8e2c6fd0df658acaef91c4ac83018c1a755c38c620d0cae18422ac7f159c12a563d972e10fc5c4563b812e06a2ae2d2972b8958e691d820aac6f0a943655635853e0bcab19c50d0a2e08e2b18c01304a958be0e981d5137e565c4cd562d88fe119a11ac521046955f6249957d29dd574623a8149235d336623c95d119b11986ab68660ac57159c12956298362051cae391ef05b5589e0258580a65b145499656238686588c25456258a1a151ab11d3852605585eb0b813eac4307440e78230974f030c5d3561f85860b040978206ac3b1bbc373858d2af1586e2c686caac33082c11c56178252113ab0ac6110d95584e1f0837d08cd58462ae8590ac1f07440ea82c0ac1b159c727560ba7ce1a1443286aaac1314ac33156078a1a150aa5ac5af2969581637386f50c1a580e226867887bb11241ee5601abee1352affc1212b090a460fa8290abfb12441d455f38a5657caafdc335066224f49e7892cabf31ce4056429185220b02afbc335066210ca9b5d36b03ea21124a9c95112a613524a3c943128e1352afac291058557ce16580aeabe30a4497d55efabde300c21f8bf4abdf11142218bf0abdb2f9c2218becabc357845f055818a565602367c1d303a255aa332c47108210f761ee92268cc319943678660abd71b9c37a861f0ced57a60a98178abcf06c451655e5890a11b29b6c12926d9578e0948449271d57861a18bf0abbf024c12a43b1819604841d8535da6ba4f721d8c3430c6e0ec2aeec1031bd94b76298836c8913122496e55db85c2094aaecc70d0951575e011801d01b9575614691beaba704cc16344218242108211ac06d046957468fa84a4aadf0bd414e82a697970bd45e553158a5655ba1d8d3150761573e23c951cab531c2c29584430b7a56a495055cd83ea08caae5c1b125555726236846702ae48daae3c7110951571638884a0ab87061c1d84ef3a2723bcaae0c3a525f956fe98681a8ab7b010c19c55bb854e0a4c18455b985da06a2ab4c7112ad212a2adbc6290a0156d608581a8ab1b56341b655b38d42208aad8c4bf097a3162ad7c50b068d56b609982c4ab57010c0ef55a98f5a211aad3c70d036a111425480e5a30603920f8c50b03e11e563ca82b8ab4b1234966486f829221bc9c455a39cda2b3a8ddd1bb06f156861a780d704ed5586a4680692ac1567e1708308987b331463d82cb1879567617082a696ab2da41658b5480cb01941045593811a564aacdc70d2aed566624286caab2f0574179548d80d2081a77cc31f291a198a779cf031df23bca986c19b261a09daacac06708560d42a71c01129c5564e0b780baab2346f4433558fa6be0c9a99bc1b7266d4cb61dc8069069d1f9699687e4ab1356245975319a63212a2ab7c70b2add3aee0198ebaab1b1f4c42d530d85ce025c986558b85ce095aac4c3431665561e0db9576ab0b0d0c2115583836e111499b55818a622ce207dc1a101f54cde38a933722d155fe1d186caaafb1a2493c557b804602eaabcc48b0d9555de2229503aa0612a2abac1f523b502be3198662815702bc00180aaaae7017c9185571a49e12a2ab7c6330b7a198cab6c857108155ae0688276aad3206442185bcaab7556c59c546ba8d6046aab3c18f033603eaab2c05f069d558e2ef8101051555862d99510aabf0f0c2da555d87725442aadc52b1675556608d800b0159555e0808af8a907520c3e2555580360952aa9c27104a5531e0a681109bd313946f454b1807652c2a52c03b294952e6a6394b88efb097c3be545189b651422ffc4e10bfd55460208338a79b11cc9e6543b807e50eaaa7cc51220133660d88cd8a443064491052f18e264bc297bc1b325ed47369f591ccaa2b1434a8a54ef836253ba6bcc4751af1511601d9444aa9b00fc0ef467f862a19faa5bc1c7296d552e01e8338aa93113409e543d862250f25ffc47517fd551e0e08138a577122c95d554583664ca2958c1b52561550612f9540aa7b08b4a9e41fb825e07ea8e9c03523a552f627d94bca64f06bc997531383624c9a96ac48525a948a62439312864f0c9c91448598396216240ec1c7103953d602394f4aa8705441795541810a1554122553fa61a0942a9ec4ef0ce24952a9dc50d0a1e1bfaa49c20f292554e6047808b233554de26284bd0a8554d6298852b122d54ce033834caa6306640c8817887d3007409683e8aa5f15941c455158aba13b426a5513891a121c1f855118a2a0d3aa86c063035107ee0fd82c499df088467754f5845e47f2a77c475094934e62208d38a98320243f752f98b3203143db87b50e921fa442192f901d552d62d584d4a6ab06c438a935490f71c5443d53cb8aee1c142e1457ba94e154c1d5951b0af54dbe04782569d0f1b9c37786ca9cf306fc43b93bf09364dba736c71f2481376e310867a9af305246bc416b836205aa6bcc1b102d934e638693ca9a6b1ee48b44b0b807e2c2a67dce7729ce376a57cc5df05110d4e1a98197033e33ec69a94f5296a35e469c8e79073605e46a98e8702ce127424d849f07162be473654b5873e34d2a3ec10328f934d667d8d3506a5500e3f583d6a3ff040c0808e1ca357127424d85e907e537b601f91ab03bd)))) (q (q (ReplayFast.packedGroup 6 0x3e0c7be83571ef516d685d9717215d03de2da86fb2cba03dc2e6854a81ef5c7c07b86ef0dce4c34b4f839b0df94c3637d972101ed1bf6b5f833e8df74c342e6971f01ee53d409a956100ee01ec0df8521060616d437e86fb0b26152c226830701e206a4aaf809721122fac5e992ad1589558607b807700f606fc28685b50dea03bcb22955f0b525c0c8ed97190a92186c15382fd2c02133cae0555f8a1a152c2a3861b097a5c4aa97d6892b8d4c36b8f80f70dde1b9cab080f700f604d40df85b50dfa1bbc37d86e70dea54bc14f81e7058612dc25c91cd01e206a498683c72abd54be07b81352e1a01dc03d81bf2cda5c7c37e86fb01e254bc0d456ada0c2083c809552faaba03dc07886f52d3e0f0c9a7952f021a5ab41d45561a7f20e6c36545178a2e5582b8fd71f0b6a172407b839d2e4301dcaae967cae3f0e742da85c92cda03dc8b986fd0df61bd407880f9026a01dc0d486c92d7a042c0ea955d2e3e0cd42fa8e7907e21124a62571fa69e5c76313840ead7b1b1415345c98b925af2a97c6f506660264a9784632b824d3cb8dc627054d5c6625d8625054e0bf4b00571786ae42c2838c21320a93fb6838821d042e3fb2838d03d041e41c27fac2611fe95c5638684a4ae2757041534fef842e08747f75711a0d644cc1099020ae1f59d432b865b22055c3607a80f6a2e7011cb7e5089a2e65bbc844825b1ed93fde28684f10a8d3d3e7a7826104be3fda7a7cf4f04ba3c8ab85c2250eee1eca84dd04321363e9ab84c05f2a215c1e38a8b6aae0b31e4574847518ed5c0e02e96d0ae0306642354809867211ec3dfc8090f7d5bfe7b582131e695bf627c81e6adf743ec86a835721913b46768908e969f0b2c5a756ebadd65be616482cf188d5bde640844319255bd628b8204a5331c4494c85c2ade73b5485d821920a95bc628684f30a8d03de07b80fa9da33fd412f8f208c0312cc3004ec387365ada753ced1042e3b0a74ccea7042e3a62785cb2d16760b2c5944ecdade23c2c10b8eccade3088410a9074a11f40947c2825b211d5bbe8b9825d21115bb621281109093212496256eb99260b3461a56e996ce2d4c1658b96adcb06dcb7256e796ce06bc55956e583622aaab71d0bb215e0d9476a4ea19d420d5c75356e18a6214bc6624849909259daa20c08928815b7e78f8fad02ce4042b6ecfcf2152218487d524980ae4922b6dd17f24b141162739044adb30b3c1668bb2adaf086c7624ecb89d24412763cec7043a083c7654ec79d8e3bbab6ac4e309ba410ab69c4df09ca13ac8a556d18a2e081a763c2131d8d5b3e12e8fbcad9b420c12e90f6ad9349ec77196c91d7149eeb65927b1fd55b2e10f821120c1319e6338cef99de3b8c10e8eb8ad93087c1098ec4ad8f177430356c59dca5b0e75c825d1d9d03de1d286ef0dce03dcb4f83a30d96186cb0b56c1a1a63b7c1af90f4ad7f189436556bd8a1a5aee2768546ad73432ca489012ad6f31847718ed906ae3b5a630cc6106be0d94860534fa69e113ab5acb372d674d5c59656b18c4a184c9294b5596aa2e6aa69c71129a558f6b1e8443088a2e12b57cedf218e0d64869509b84b6426ab45c7c310cd59a62a9907eacbb1b9c37a9668ab830754b2e45b580fe16d407dc0fb24b116d603f85b52b8258de1d196368b6b570437786e72d5e16d42d495c107465a2a2dad5c10dde1b9c2da96af8c3655fa2dac5b504755ab624296a50bea0fc22dac3c70b694b3e13092ceacb317d4b2c56ab807e3abab54c4e503bd5a9e0df9616ad4b1b1c15356a3807e50cab50c4e324015a7e37786e72af3189cabc569d8a8259b2b4dd0af21620d6476a53b7a76e4332b3ed67d2d335a6486b835521955a661ad836121815a5e0f296958c4a1402b49cee306c6432ab48d013210e0974880568b8dde1b9c36596372d155a3e83d825d200d5a36804825d20f95a2eb24823aac6f1bbc3739636ad131c44a6552ad8e264ab49635687828e5262b42c1cf03c600b2b0bd61702715a0e3d3878926795a0611f933cacff571c29594caac6714ac2e255c1ac660344ae047ff8f561ffa0b5c14908ea05aab19c58d0aba01fcb19955eacfb43d48698357218d59ee389831e988718c462156799ed619547b7477182021dc2b3bc7130b8559d685b90f50caa43e2b39c3591f214c463889310ace306dcb37c715095247a49ce45bf8e2616fab36c6e70dea59ae30d8676acd3186c33c566790924b12a6dd60f29b55366b0781332b5a57d4a6c5665821e1032b27c683029211dc22d5601ac9e0a728f7d31323de4c8aab8c3dd0892580269cc70d088255c469c56638332068404e917e89031204365566180ae07ca54cc47515315946387965095db11cc576565f836e12a2b2ed64f0059596e11d823300f2082a072c0e5094d540e38686310882540ab2cc10f07e11a8641186a10cb9595e31982cb1df156be02b95aeacab06d4acd55878e1e561ab29c47f07e61032b0ac6ef0dce5852b28c70319294d7623c935cac9f1bf437d81072b694c6698c836aac9b1c343878c909df31c3c77c564b87be10da0fdc1fb18c916d61e185b4ac9313bcb03564789e2581a0c8c515069503ee0c880fa9d0f2bd423a8c8e94073a1c5018a189d0f11147434a03887e280a743c44313f916d637e86ef0df61b9ca9d9607097216d2621c6331885) (ReplayFast.packedGroup 6 0x1bd4373867c8c2f5b4cae0902d09b240aa305c60b0c2e1352c07c37f0add602e2458410858f18fc16356538ac6602a51ed653082128ee51e82cb147560365b382cb16a5602ea908253012609f2c04cf2d02ce3ed2c03c1c126b16016068827ca70b04a431e844b086d200e0a48802a54f031421f92a7270a5d229e2d5c7102e1f449e255d9836a5762c01c58d0e3249d2c00c12700c9574e32495d2afff44147b7825f21155ff60e08774aff71a6417957f9876654cabfbc4fd03cd5fd61d99772afe714ec31c57f1898612ec2a157ef8412465c030919aafdb487408b57eb8fd60f62bf4c1f504f95f9e31f91daa5bf06cc05292deac1318c42219608900706c423a920d1006116abf2c4fb2fc718848c341ed8f1e07242ef81010ec21c940f68af8a68312749a057e1898612ec2a4540da67e0a72171c5dd020650320bfc2e30539039e073817f01d95d0e38587b30f6a215c42197430cc55f7e2fe85750d4d5f76384814908ee52629f2c0c527c91176253880308b94e8e9638147274558ee12880932c755f6e10782111da95b5eb6b9054afb3186c33d57d78b36532e38894cb2e914cee388933b2e915f56b2c93ce8bc704142f157d389be076abe8c6f52e060b12be7c5390a7e1352be6c6ed0875459e27184dd09ce459a822c4dd20895f2e26084b90a855cae0e9972aaf931504a5d55b5862e04acada863f0585424e14782be9f1b494c2eb4f4f9e9e424c816825b1f194f5e0e4805527ad55de1d99572a55f13946d294448f2b19c495743b18b420ec20bec4450e1a14c416681eb015e55dc42a817d0f2958b630d962caf8f0b240f59054af8b072c0428724a493072492457c3893a127cbda4da789d2369cb6357c18bba0f62bdfc7210bad5ef637e80db2ee55eee23c81b126fd5ee6ba491e92cf5187630e860d09a916c618c85b10dfd2c460d88b10af6f0a848df57b58a220d2abd9c5e907fa18aabd3c15b2f4d02460228090af6306e409d57af845a152abd6c7b922ed5eae288942caf5313bc3154561866613d42b057a782ae00b2b16c7170cf10e0e1c1962ca5ff057497f57a5890a119abd1c6930d2e1352b0dc7192c355e863b69444af3f143c32084d4af3b03f49ff579b809602eabccd7852f2f059c3ee9795901611f2bc9c04d230d15862b084d48fe71fcc427437b89321254044855b06f55e461339436a313154cbc491890af1201ebc488072f155e1624c84952f095e3e08082ab15f15e3624a84970bba0f4aa60c495092e1774bc594c107a55e2e24a84932f150246048802ca513125424b85dd2512219abc5c6a508f54a2694483d2af13126424a855306e55e1e10e954caf0b021c1ba578382ce5dfca60847caf03059c23e577f892a125c08183d4aefb0dd4403c7c7100d178e2f18288a46b01dc91a577b8aa60de2bbcc44b2e7d5dde23c92b09b53011c02e8da8aeeb0c5c31f86feaee701a4bb9516b8a7614d426a4fa18c7a19da7c7d16b04153e267c48f8f06ae3e82bb9c51d069d5dc63228438a7170ba49c5576f8b524684bb1d76304f15db626084b90a915dae1aa8ed8a7ef13a49fb57698036034c10491a0aecf0d0c6544aff86862bfa2f6c5f10bda1bfabb2c6410dfe17c421d576381a6095abb0d2310a22590403491a0aebf144c1045179a2f20b7abaec5e70bca1bfabadc1ad014a05b2b09c6932c255d6622693c2a51f032c94757578b4207ac2f0575589da150a31cc63b0c721352ba9c7130f7648948f657518e3e06f2ba7c71d24de18e43058676a58306cc960528d83660314389859925194b0696080eaae9b18fcaba574b8e3e4f02ba4c71123bd5d1e38b86caae8b1c2c8ef88171032215c421865d2e871b6c2e25741885e019c1a8573f8c7a10e2b49c59b01864d22a04c04d28113b7eb498edf21ea0d948635693ad260d9c1b08ed6ad5b04a409e5071a0e25ab410e82171fd55cf61a581912e77146437f5739aa76150ab9bd71f0a955cd61ac90ceae6742e485e86a5217d5cc69b0827d0b660642b97d53102795cb69f1802d24d6017413e572b83a209fab94d22f04fd5c9e0d988488cc314ac3309632ae4b0ccc19783a880c7018c1a65723836645dab90c52b0b3655b49ec52f983661c4c97c91768f0b166c13687852c671c2cb1953a983a2131c25f81cf27510a5e26784d1052e00b2a3fc4f528fe1642b8fc2310a26150ab8cc4c30a85561631884432b094b7e96f80ecae2f130cb205713896e13042c85071a17641c4802556daada1712b86c05f01015b5686483651dc15afe5c0852b16fd21be0d680a510dd5a862af8590ad3f1bbc37185d6acff1c2cb3f56898a7614d48f853a7847e1c4c2cd968904d605fc0c193a6ad131e1c8fb87a30f5e0b7c0bd92c4acdb4cf41d787e90f15597629b853d23e159468fc939c86a70d4c703411d89d636f208bc11d000a045ab26c5110a8d535638894d4a21b040c080910c8a1b1434a2752b9a5723daab22c7110e0e3262675ccdd19d611dc58d5601973211dc55955f58a5e1702af8cf6b04b6421a585c4e916154e960db93a4ab8313acb6a55ad8ae25a82ab0c70d2ca1557e385964caaa7190cafa42918c860a42981c5a1260552362b3955287d319041f4544589ca5112986c6432be11226347848887bb19041ee4f7b8c9256b237ec51d29190f4619683d08df7)) (q (ReplayFast.packedGroup 6 0x1aaaa51c331066a4eba9d0d3a1277152660529498a107420c8075493ad9a403aa31c8e925be22ca841d08304b63d9a9c9c19f0dfd40c602184eb2946541a3c8c4eb2b550b0631f82c08bc70aac3c885e2a05340c481447df907e25b23c8c7910fbe24124e2c7d7294d27064e09269138927064e2899d045e27024e2c32f066259f44e28335201e43a49c9820d023a3f2a9c9c99d004212f4262801901024cc61e38546a06340c41ab903c93a31934a4949cd838e00ec0439330939313aca3149c5865e431a4e0c32f066259f24dece6d080d26e601a84e51b4a07724d9c70719b1267619783312d5d259e27581dc926b1bb43718678920b142cb3048db8a42175a46bc47108f211ccc33489f8ae25bba353c0a526511076187831112bd10562cc967e880f101cb8e89d0880f26742038415138a107446b847108e6617a20ac571138a1c1c41f89672e4a027c20a889f018606d49c984a6882b107405b88d6880f2714383841d11ae24d441f89670622236c4ce9849138211cc4dc8407120a2734c3289bd13661a9c436881b0faa129c250817b082a116a4d9c9b9133a0cbc19a85f9081d101e3838493065e0cd441388231036219425086a7087a17e4203499d883a617446b4987836a4a6220ec41d138924d619983350d0a615a20ec8db083a27343818905107e259c1888333066a124c0d8847930b61294409881b104e4f9cc2b48db907e259c2cd85a113920f044d9441d926a271438384791372236c4e0868330b60524c3289bd0362124c41f896706221294ae88813024220044c3845b089a18fc8ed841d24ce208cbe4859b139124d641f89670186032c44f83c31365236e4dc847f26f2063c0cc9548907f616441f88db03862744c35899d0d0a60544e488d7126a15dc94189c4b0d7616441f88db03862744c0a89c90e0a0cd419992ff1382235c23b89350aee4e24436881b26262712c34c2e1127123964728a1111e56166181971d865e0cd44dc92db89165c7246dc83f078e20fc0e192db097a132c2c8985d11b560561e3883ea5b720fc01384cb05fe095c07b92be927b0cbc19980b7091e0ea246dc0b72e49221605d908890df03142cc9348907f21bc181886f110a61642389855127a236c47981c1277623b42cc88c70e0a4f2c41f884d05ea61a4469493d860221ba442c86f30b261ac44249398382049cc0a82c2925b124c24c89dc910b22140d69855099e12f426584c506620cd4c36893912b6126406292db26d624b418789472626204cc378733023e0484920893d0dca10eac37c333066a05240a3894125fe24c296dc88530da256c26784bd099613144a388fb30aa24e406281ad262620643a392dab0db4f8444280a502c2009c00c80bb035a11c4c2a84bd09961644c368f6d0aee279406280e90e8e20649228a1cb0db02944f08a23272e2852c35c30310dd1d663ac8d78911b264c9e789fc910b22cc44288b70e42009c26582f504ae4a4c0c98322910b0c0444281b108e21c442538815109a2234c358897066a0ccc97f88af27620be445d586b8e2211c4c3488bb0916229ac34c57727b9619e4429849115d6166437830130b1287ec338a190e22287ac33c70b0e1a2852c32c44723c510261978335081128465088a1cb0b321bc013801901766162c31c8cf279e2382508c4751421618601384cb0dde1a4412b919ab0b30cbc19983a9004e132cc2c82f504ae4eec0c99292b0b312f426583030b212396472847708f22822472c8e908e62392afbc8df08f227ba437c86f0b5261629d7c1290869478e31e95f6920b0cc419a86330c62261c9e789bc90df61644e28333065e241444f886f0752009c00c80bb23c60c1c4e851e3b0922704c2d81b5065e0cd4239868326fe17e420789b890df06d42b8858d126a274438391e3102a213443788d730924ebc4e0486f88f221ba8f1d3132696478ac2fd849138124161d0890490df06d438384a7102a1d5c19983352eb621bc941814513821a042374905920a617624689b8920b11c4482585b866a111421f89cd270a26f2482c8d730aa26cc44f9859138a06d40138019126a02ec052890527be273438684a710321d1c94d4905913e008400c8905010201cc74d567f888a59fac2cd85507915e9619983350d1e5e92c2ac5b330a9615e4ce868325fe27028f1c9c13092235a3f3c34323c610fc3f3585586620ccc06d83beb0a70cc419985a7077d61461a1984f87822772c26c23f3085612e38a91e9a56a47a4b91584982a64de2c23c32f0662452477a984586be44eac21d29b30834c2499e519181b64642c1fc989279e279a8f3d3a123cd60f625b84c30a6a3e322f8c5f107d54ece0dc93b2abd306e4af452d782964b5ac1dc3c12ee560e65be8445170160de2228c7cb06b544c0bc58338252112c09e58318916103aa88d3652a2209f2230c6ff08c260aac17c4f52b7160b630f867ab05717b41f85829858a609e28c864928591f963f2930282fb18cc0be58258e2214ac2229318b04711142989318b0431124913528388f206c4941581f8786530ac0ec5190c7a50b2c0dc44b2859606622594c2b02f169cb84455d8aba157c37f58158dca0c8aadcd15309aa158c8cd42bb857656e2c09c26f05e517de37185f6a78718fc9e158118c3e1402b69c5e907e1592e04980950add570631e964aa05b) (q (ReplayFast.packedGroup 6 0xf1420e840727c220fc18082f50cbe23b44bc89ad129e08fc8f746a180fe5ada32fc7070926280c26784bd09961314ae388151032206c42688430cbe254c49886851251197e38385772346232c4b1847927b9107620393e1107e06c418082f5118e232c476929f11a510261e28409036e06c4203830111e5102620e88f308124ec2317c59b2cfd102620e84090f5a281451383c514061a8451195370a5618bc32f88bb2fae4a9c3a5c9e530aa25fa350c41d11e61eb45028a27078a1a842fc8d3903720f14513870d0812280c265865f059622ec4cc91df0eea206403687470f760becaff897e8d43107419783352e3a103a20ec7ad140a289c1e28a03083a1a842958a2327c24cdc203441d878a289c38684090f5a2814501832f066a107432f88bb23be205c40c885710864f642fc840f08e24ac43a547cf83261dd23a5c83f080e25fc9f091ed1445197e5138021098a06fc03f877513320b2c41f840704164f84a9b8238883b1c34295865514464f8420382cb1332049c32f841d00fe496232fc52114060cbc198806d22720d941af8829227e1004c2393791421107645d92df12b510262048a270f5a281431883c50e1a248c50185310cbe23cc0d886a1059e20fc203897f038210741e189e50dc31684b1146a18362540a32fc9230a621eb450286310e1a280c32f83010cc6101c69a885e8cbf248c16782cd107e101c4cc9267037a1b948ed441d924614c4010801911760204b2a8775059a2662204c3c50f5a1c1c20481b92e4a1074485891f121e18c434184730d42197a356c2cb2b051a8650186a110261282350c90b14061f8c3fb83c3120e570c2cc83c71235197e38384931406008400c833106660204444877523be23fc409881f061e1f9c41187b9120e164cb9183bf080e0684aa3441dae4a1074506847314060c049238406883b5c9438384930f5a12f426285310a92197c16782cd107e101c93381bd0dca1c848ed841d132a257c4c5898f23da166c31886830dc1197e0b08301080e18be0db833522563f6408181172b0e540c3a6862f280510261e28409117e23bcc3187ad11c21c1c501832f066a14c4350883f080e197c9338841108e20f442b881b0f424f6433185f9059a103c467847124a20bd4b8a828111a605ec9a846a18a6206dc16795028cbf20fc20388cb038247b49dd88ec89a714bc8f64409899e12f426584c509a6254c26983c5098a12f42a488fb1406102441f926724d241c2269c7ad078a619c2698a0308f21c1c0d884a510261e8440b885724d21a84356890f0cbe2832356ca0308f21c1c0d884a5102a1d5c0a4975b0d5a491c17a84068d430cbc19a847f081d197e50189f90c6214c433182cf054e101c14082f527722692269ca0308f21c1c0d884a5102e215c19983350bf210049bf86810d06119c4fc8a0d121e14c49ec4409859e573a1e2c4090f5a27f450e865f092e23a450c888d0e06617c50184bd098a244c2a48531078a2854be484d311661d2c03683c313ba4a84ad487cf0fa6216c350474b837e1c0c3ba899302420b34b04885d0ffa56141e189dc89a75f240d68cd926910f16489853106621d2c1e288b300e6614477e43c5940606fc1e2877513ba264c26983b124c225d23a5c9130a62008400c833101020f144ee8343223a0b3c9de84068cbf10244748a1d14321c0c50184cf097a132c262874b0cbe21549f08407035e595c4c9877500da01fca31894690ab2864204874b11d228743818021098a2854a9b8855107e101c4ba88e52ffa5862472c06d00fe22cc0d68cd9252a47b232fc74b11d2064c0df81c1080e197c50a8855af924ab232fc40711661d2c4748a1d0e06133c25e84cb098a0ccc19a985313ba197c4d492ff11ca28244a388258292526232fc8b3080e1eb44fe8497111a1c0c50184cf097a132c19784c5066a1a140a388550cba17e420784710cbd1d2e50e87030a5628543a593e1080e23a426784bd09961314199833525fe23945048149128e52641e388b28f5b1124a51474ba7c20c2232fd499128d102650e8a190e060cbc19a81b92e4a282424a8683091a102420782fb089217e44d489fd0296209450a87ad0a62244cc278825142a4f8420389a9111a617c50184cb10aa197c16589930eea01b403f88b32bfe25d42d087bb0e9621c2affc1f52edd2156446985f1406217442a87fd0f42208cac295ff05ba168408f8993050225d40fa82be8f5b28743818a09092a1a0c4128a1503722234501865d10ba1ff43d683c113ba57fc4c9877500da4a82412c88d30be280cbe4852b10495c962419848a7630c04203488d86620cd431886331119336606280c32e491ab623c8707140606c42528815109a1a0c356814919b2204c3d093b104be4c8c44b95fb878e26b2494c9290622166c41386310c6657eac31c331066a18c43199862b0cf280c4e05865860a101ab66c599109157462a08236a3c71c543848a1c94075744501843d2d9a619421e91e330ce528c4f35867888227d28f1d865087a478c21f89e6b0cb27bcae889fd087a110cb668a18b0bf0c2c188883f12e961761e189dd30b70d0c981585794124bfc4d458158e261712be4c5990b365c964ee985512e95c76246848b11e55bbe0cc813cad9b0cbc19a862108195986c2a896ca6a74d4cb9155d1887a528aad5c6830e12) (ReplayFast.packedGroup 6 0x6bc0d6889a8997068409e44c58e26533a25ec35f2229106e7c183571ef90cd63da831c86633bac1ab8eee80570d641b2911c8033280c4e0802b089a1dec00c8a03266e27ba197c1272471009e116854680431744b5b401988361f7c19a8331065e1dec0158021004e132c00c891323c60b244c992652fce049c146926704ae4acc04088b3247201cca31441b8fbe0cbc3bd802b12260b244c9863f2eb227ba19ac4cf097a132c26289468663133c25e84cb098a0cc43ef894686630cc43e984bd065e13142a387df0ef600ac48982c9132618fc3814331897a0cbc265869f0b221f7c3bd8709097a13142a3830b00560cc419a8913142a4e1429797c90aee27f48b085bf1d22456441e841b0cbd0cbe25e84cb065e0cc441286a10b221eac3a587d30fbe285403f88528fa71dec501885e8e971eac350877b104a478c0158a03066a4e143e98a1d1176281451192a70ffa1d2a3e9c77b14061f4cb3888b28fa71dec50197230f6e1ed440d8843256a2854be493ca8d431a843e947ab8f5624ea350c02b0a820cbc19886a08fa720943bd8a030fa6217eb388a1c8fa71dec501885f0fa622ca42fc02b0a821dec41291e314060cbc19881b32e461edc40d8749256a336463080ea90a715dc9db4825911a214c01587170ef6280c19a8825116e22cc9c28541078216340db87151156228c370927511212096015832f066201fc42f802b066a4e141e188530ef6280c50a89e1104a27fc0db87150dc225e2446c77b0366214c501888d2cde2852446c58d0056150438b969d0bad217e2a096b690a7214c3bd81b3140659bc42f4881877e0f2242fccd90ef606cc389885f00da4b0a42fc02b1406267422689ee90a71f7c459807f104a25d40158335270a27f4be4877b065e0cc4b5b8521302a211c3f4985c904b280c03f899d00561c5c197833101a2618497e96b7074a19c4abf47df8ef6280cb3847ab8056280c22689c08f3702dc983477b937a00aa381c7172cd516760528407847e3d221e2d7db2dad0eb6285810324910cce3cd876483db460c3dd416b8c7e0b1207fc707094900ae07f81ed075a0f0c0b597a50056233c50189a911a626944cf885f102e204c3fc88570fc66164afd802b1352233c3868a030b3257ccae1877a81ff03fc0f6c30702d503fe0f6833302d65e94c2c847102d603fc467870f1406491c459882514110cce0b58027065e006419983c50b1a02ec1d443c5879261541d6802b119e280c4d489ad112e0c944b143ad85fa05aa1b8c28d25f50c9629597d682d700ac46783c506660cd446b89a113ee4bfc38189eb092a1a0c192816b13aa61541e0896d13e6166c203416b878a00ac4d0816b05f6237a0b5c3c5066a0ccc01589a125fe27ac24a88cf13ee1c0c50189ef08e61eac409868311ae0c9441188150eae200426784bd0c560584429849102d50c9618583110fbd05ae1e28335066600ac4d092ff13d60dc42398881119e0c9419783310b3a0eb489d91570bfa17ec3b0816b107f1ef48dc47ab8e1a12823bdc331066a268c9e7898281ff00ac17e8930805700ac07f81ed878a237a0c4c17b22f100ae1e289ef0312612401588cf078a280c4f5847303da262447693b0831311c4467802b0e061a1418683c5140607b446b89ef1312124c3bd89d50f561edc41385a1031225b23d5c81b09411dee501985507860f044b688a713e65d242cd927883db0cc419a93cf078a280c22789c0805700ac1e289f6831320fc165916881ff0f1401589f702c20f14afb83c501fe06c44f740ff81fe24b41e289d511ae233c38181ed12da20fcbd683c5119e1c0c501881f03111d763bd811883db1a141868a030b42209c40d8189894a27ba07fc8d7119e1c0c3428147061a0f14192985507860f044b688a713e606b4061859b111a0624438960b0eba1e343d585fd02da4974908826d2772021401c80ff048607b49ea488d940646bc4f7402baf4a00aa203c52b233100ae467888d005628244a0870d0782276420383c7115d101e50191df1026207c8fb87b92e4620fcb4089708057223416b83c50056008401383c1078e236c41f840701ba0c4c182986702be113c0e0882a91b723841e388b30b1a1c6446783c514060cc419a81b31382113c9a793cf0dea264c46d965691c30f1447083c511be11d49ab985891c31634501893d114e0c14c258406911b0f144f983c5111a27aa292c5230a4a473a446ca1f061a233c24a868911c22234be48823107a5f24b1948e1943e0f1447088e5078623a42cc89d491db0b2ca8e48e9943e233c1e28331066a23a43188633307d23a63448495061a280c411957d1026237cb2f986491cb0f1445348e18d12125418688cf078a280cba4881311ca18c447048e594065d244098495119e0f14198833513ce4f3c4c4863311c3208c2cc859b2cc2275246bc62d078a280c1988335269e2702467c3c513e9232e383926325024e22463cef51df60d5c78248bf8a620b34b2a48898a5617021e2c3c5065e0cd496d485f8e1a53ba42ec7eb10965b1a42dc70b2e4121561ab8fc2908341e4802825d21791ff60da933a8cbf0ccc19a882327ce1a0cc2b441da0f2401412d8f5c881306d493e43c5878a102432f841c8fef404487590c9023a3f323e9c8d7248d1eb638391e88cbf1c1c50183210f6e206cb2f441d8812))))) (q (q (q (ReplayFast.packedGroup 6 0x7540e889c313b6264438495d32e4627ec3db87e930b50ade07683110f1a270c4ed87090932168497b97230f6e1ebc3d887490fd247dc42687bb075e4cf4bab806d122223a44d388b702ba250c3408a0704be208c9c48455056d23a60e781d127ce18ccae88a168f1b03b4383878d2ce24e749ab92f70f6e11cc04f87490fd21eec836887193ae26ac4e9478d836a03b44d8878d1336057449989bf26964f34409881923ee1d1c99e825f25351e363c689b713951e3607685a111d21c1c24983110c6621c43c69681126526de0ea81cf136e18841534305916a3e4447583050602271a182ca1313be0c14510870701da4d5c97b8473013e27c450589ab82a65692182c0ed060a0bfc4e389ab12964e7411f91f89f2303b445a8a1313be3e445109045138e424eb38939d0f6e1d243f487bb20db0d74981504581da0be44a589ab1fb30294c264f91a72e02944a54f8d86aa3e427bed29f11293d1694f89a69e0b13b42c84ef580ce5432777c0a525e93bae0dd80b7091a3b464fe81789d9f026c2b682549d8f03640164e7980be1d2a69cc1490362117269ac1b524fd0006000800902310f6608183d899b311248f94c658bae318637a86e70ced316626a88750a85289e94a9632944717a41fe9236804f144c0134a1f8a2a5cea00cc0192b71287600c982e8c1700643054a19803260f250ac01926f5284600c97f2941b0064be7461d80321872048c0190121282600c97a2940b0064bcf4a0380323e32500c0192f4d27fe00c972c93fb00649a649f9803259724fbc0192d1127d600c974e8c73006431c49f3803245aa4f7c0192db527b600c96b093d70064b3149e98032536a4f3c01929b1279600c968483f700640fd49e1803231624eec0192969276600c8e7893ab0064a8a49c180324efa0a7c019029d033e00c80ce937b006463249b38032454a4d6c019244126a600c9372934b006493749a38032494a4d0c01923a1267e00c9204933b00648f84999803246024cac01922fd04c600c8130805b006401644d5803213524c9c52b27b1263e35284ac93170c0c4ab4989915e24aa4c1c52d2e8525e64bc8445087e28024bcca17088627ea4bac0ed047e26044bc82fb02ba0bd4466898d12ea26124bfc25d04c23cca4bdcf1b12f63fc24becf1b12f7097c7f4497993020bf44cb4977a0a2096c7a24975835e11dcbee825f263525ce0e781d31da125c60ce9392858f07540e882c6924706c4491496f836226ca4b6c59b302922fe31988be92d701248ec49698e165822240c68f0901259e0db97b88a1b13bc286491fad963b1a139c273123d259621f83b092c7010c4b34961888e57024afc7152cbd25762d497e882ff042c0bf495b8d1e57924a7c4e72a9525062759044927b137cbc3493b824a48d2095c12b212524c638a9644925b11fcb094929811e4e2a492c01904ce03b493540e5836a0392491c70726b9247e2b391c48dc310fc370491b8bd252e21e2c3c51fd6401410a8eb892270c04499490f8b1a4222485c4e30af1241e7f990490422020476748ff82964d9a47dc1cf03a63fca479c1cf03a241c2477c99b028e23520c4c6850e124f740c4931c91db23bc23c88ec91df238c23988e691db11dc50348e98d021a0c342962e856f1ebc8fb87b70622030c0d985e1056e0632472c7092e464c9c44142d985ba0b6416f42c183aa074416048e1a306551246fc1af2639237646880a51129236e25f8509898e151a16cc2430a1103b607681d103a655ac16c488f82525de2442c1cf004a074c00b8884882f105c45442d981da223c46d83c8856b0b6415982b52465236e0e881d32405235e384972291a7031496048c988f24d5a45dd06d226e084c81248b783aa074caa148b393da237423a89e8914f06ccb66488f81b616ccb9540ed81da22cc4648925114e25941e383c1111e25cc4b480a50e2a031497a40ed916623240768925114e25940e781d312ee4b1c3da8843116e25a42cc889f2ced22de49288a712ca22cc4648977116e03b445d83c3111d22ee96387b510861c4c0e781d325be0d9c84485710b8122de4b988bb114e59bc4b248b3860e22dc07688b312de233e24395e8916725f4459897d114e233c4b248b7914e22da467c8bb119e15c498d48cf924a03b40e781d3211103b645380ed119e22de45b815d0611233e0ea81cf2e3625aa076c307114e259405b888f074a027c45d897d0e125c8c3db874912e64a6c4b483c1124a229c4b28709111e5c8c3da88430f6e1d240ea81cf03a225dc2bb8fd1202a418c85580ed0b820844a1d48bb914e25940db8972916f25f44b788a712ca25cc2399356916711cc4b948af83aa074492848ab88ee56aa453c1d503a2229c928895c914f39b44bd81c1277625dc38588a705ea2584181897d0d0a24942bb86a910ca1e8425f84cd0b220c0485e82f512c2074446493b90556418a453c5f90b7f07540e782a682bb05742df48a38e1e4b0244bc1b108f25c520f6c1ed256902be38680ae84cb052c34482df04ca1e043d348918a2608b491f488d884a4d823a9c04109ce1d4a42fc6690cde1bfa429c5cb0ba65d72412d82723b51f7e2d497d08fa713ac26e90128f57084ca1d46758dea1b9c33a477b8c76147a3a5c04901011a8600c86950d3245aa32fc1b1035e06b453d45bf83aa074c34d82f2899f) (ReplayFast.packedGroup 6 0x9847f48973055651d40f941699e3a3d2c0b4803f02025af43928f570ec65aa2156c23502da22e4183888305fa22540a3830311160be4076823f113606bc18881d503a2074c1598893055a412c6e582ae855b03b418881d103a60adc156818c856f07440e98da305563732159c23502da22e4183888305fa22540a3830311160be444d81af01da0c440ea81d12ba60afc454811f092e063211ac16d01da030c0448025002e0adc18182fd060e02ec15982351186234411f84072e461ebc8fb87a104d64bac36b88e3262e051496a4407860e1c54473426d847e030c3c587b70eb108d63c6816d056e0c0c17e8307004a005c05d82b305b603b406184d1097e13342638407125e051c11a878b0f521edcb91831d0d9a1b4438782dd04da254c15582c1125508d6181830705b602243a483c112961c4c96387b5108603b42cd80c3039e07442e2823501d5101e3c6816d056e0c0c17e8307004a005c05d82b3080e1d1424487b68e8b4e744d3448981da030c3a4887900da5882203c0a5056e0c1c0128017017603b40e9840685670b6c07680c3062207540e881d3056a23bc46a899b014a08fc17c8d211e963ccc0c682b3023e0afc4c242db836606b446a42b782da0adc0d981ad139e0c0447842b782da255c3c684bf099a0adc4d7815d05f60bd42448a0f11e2255c05289cf01da030c3a2887900da21fc3db875b05b521fe0e781d12e461c3cae88a248e8b283c4788957014a1d143ab82db9af2286a15bc16d12ae022416d814711e20c041e082b68eb309ac3689722856f273c51082b725890b6e076823f01860be416d849314350b6e076831103aa07440c6811f05b60afc4cb42db83a2074c16d82ad855a0acc82642f981da08fc3c587a905ef09ac36b931685b703b418881d503a2074c16d904b0f520abe0c682af21190ade50d82f92ce10ad64c5893282db022407683c1056a22d4458859b02da06dc424857711150ad634f82b5036a06cc0d682f70eb10ad607680c30d3e073c25f84cd03a60ad450987070b22252c3d188eb0602271c15b92f68f4702949ca42b58e0a03b42cd80c30622134425f84cd098e1e8c4a3967f0926254c160892b10fe1e2c3d487b7242209b4962893306020bd4461892f028e0ad49dc487f81da030c40d874923be03ac438c43d0fd301b409f47a3897e133434f85910e0a03b40e781d30aee0adc916478d91ee03b40ea81d103a622bc47e878d117a0bec480823f209241dc15590788f1b22bc47e87a3124223dc44380ed03aa00940e881d3002e058405280bb0f1a0bd4480823f1e963ccc1558f4c8f4723dc44380ed004a074c00b82fd060e240405d859d11791e360b0869f12060c24bee815d12191e1e076888703d6224a3acc1b513851d0634795988e6b18f433c46e184be411a244c5911109105e0d680a525cd0be617c80ec875f06e4b9742f785ee284a074c1b501d10c1638885c485ff030c69a4089aa3602220b6c0ed113605b444193131032210c8d1888a85f31edc3da874910861eec1b3896c85ef03b450d88e705ee3d144a142b7813e42220b6c0ed05ee3df4445408981da0bfc06182b701120c1417c816d036a0ebc46c88d52ce24e743db87490fd241b407543af836a03b41d78419014a4ca43a388190f6a4c4c9ce89cf13361a44b1743af88ea0ebc9ab893282db03b40618943134e239c4e180a502ba06b47779329140e1c04384870f0e8a052450d8a170eae1a440b6858d08e222cc30c86ca85f30bfc15b808901da105c4a189a711ce02940ae82f9035a4ca45038a1b0e8a052447684558eae5d6a20bc0250112005c05d82ff056e073c0e981b5082e230c468815d05f2238c478889f2799105e0da80ed082e106405293290e8e20649898455060626ba22ac15d05f2283a20cc92f02ba24fa20bc3af05ea24ba1d7c1b501da02943ac932885ff0adc0448883116222540ae88ad08ea0bd49ab889a856f00940448017017603b420b83af05fe0adc4a188e7047e5a0c57e42b781da071415b823f118621fc99542b781da4cf415b878a882f02240768883114222c444581b1028e08fcb36933d06de1e2c3c3881b0fd250f43d19303262e1b343408689094e12a445684710832119c45283db11510ebe04480ed075e276c4a188e7047e06b4052933d26124ca21d7c0ed01860094044801701760ebc20b88d9136224dc38a8eee882f03b420b90931265105e076823f30864cf405291f7257a23521d7c0ed06060bfc4788fd912ad0bfe07681d311b2167449b40898602022215bc0ed0e0e06d440d87490fd2477c836921a81130c140768089114222c444d84990b421c54b38939d26ae1edc3d784710fd20ebc981836f056e22e423988a5115a054c0ae8469112a0f6c20b93e6856f03b417f8489112a222c9d288ac811303b404482b708aa286c4ed82ff134e250c11f966d267a0dbc3c384890f464bac503445581da073c0e9871525ee027c22a89e3121e24da22ad09301d90ade07689b1139e0bfc4cd8933047e59b499e836f0f0e12243d192eb137d022607681d503a20adc22a81b50e0e02244d889852ba61b844dd40898e0e0584076939d26ae4bdc3db87af08e6027c3a487e923ee1eec4388031013e03b40e781d103a60ebc981933d251e0224a1587e10e6a1d0448280ad24f61744844445581da)) (q (ReplayFast.packedGroup 6 0xa441fc92550f261ec6a0e82a123fd1e36144867105220fe46c98d470206490c08c87510f821e323d4c25d291d1e4e6ac820f1a951e3624f833910ce13ac6cf85d1079201fc2a54773af861dcc6c68787a9ea490a3b9d7c31c8a13aca2c82892f8638b41488471034a127437b849b041e086c6d78d072a7a2244a6b82c28eb7144c2a34759893a127c57f8b128e8b53a41c4472f88e62ac2267c5630d8a1642244d77b00165f02210c4e92a01090e6ba82910652071c37486f108e21b2c24e849b093e139421083f71aee352c6b486a50a161774121976719a1090e6b484531aca539c1cb82431a99108637486f108e21b2c6bb86a5084235b2121c2430aaa473a210c291093a067c24d842119a2335423a8b13073e5692210c49f087e10661a18caa866b17742ef83351b25101e24e849b1c46531474043eda9924ffa19ad4e11b050be63b68790856f14ac2978ab6855f1374aa84291856e0a44157849d0c36113a15ad4a10f210a4617c8291056a37f2148c2910936545a18ec2cf187d0be615b861b055d0ade37486f108e20abc15b86ca85b736646a342af85220abc58442b78ae20a4424d849f055e2c242c682b716062bdc582859903d60c0cb8242b785220abc584858d0ae2126c24f82b708ea06c464e8cb90b322124b8287110936127465782db108e206c25484411cda32ea16dc49b093e32742cc87110b850ade2b88291055e2c242c68cbf093e327c2cc830325de31e2157c29109360abc5808b02855f126c23c8477196d0ab6a628e32852306940cb813d055a0a84152830702c209b47038d5306a60a4415784df042637b2157c1a50dee0b0c24d8d831b0a0aac6208c3908e630ea156cd53055e0a24238819f032e05e40b081a50dd2127437b849b089e193408b81390cee1d44a7a93ef0f820a9c15691b9298a177472542af85120694374849d032e1bdc15b87510f820b6c22781390cee53d49f782af1b410b6e0208033007e396c68a95291b410ade0b08116856b127422282b3888632c2157d49d1cb50ab63a8921d0f82213c8dc86050bfe13a4a968d9e8523127424d80fd07da47fa144c197034a04f2141cdf71b0234a4229825b1b9237ca136c67124ad09a640c874701d1090e134824329ce37646cf825f1af5090e6728261048509a66a08d1b1a6e09742298d22848736442298d92846b006c04041eb836e21220e2d4e11c31062637186ed2c0505b637a86e70b5e16ac0b4c0890cf10576ae681f50522078c0f2812b13662852071c6370841031e2c2858b09a9029e2c3858f0c71022630f860f09a9009608183d6803f139c35294f110cd005e07180a702ba073c01281d103a6005c044801f018e0bd418088d1017623740b49398803f029c106801f039e07440e98017120d031e04480a701da073c0e880c704b63fac0f588af12e9031e04480e3014e073c01281d103a6005c06382fb01763c7c0b4cf35041e1072063c0ed03a2266c45797c713010226071815d018e02241d581d503a6255c497841905f60bd446182db12665f7423b81490e12239405193530f6e1ec43ea884d25b222ac439920720ed038e0e980ed014e05740718025002e058405d859d018e0b5c18481d102d207ac7369055059a25420b4c1d301da05740718025002e058405d859d1311038e05380ed039e07440e980e302d208fc8248ff3041e41e20b4c9131185038e053815d031203b406181b302da027c07187470e921ed413688d702d1062607681cf03a601b40e281eb042206220e2c1cf03a25b5c7f5416d814e03b40e881d302da412411f97c7131105b605380ed039e074c0f5816d03133fcc11f898882db029c07681eb02ba06cc063820f063a1ebc3d082d706360c2407681cf03a622bc4c48997047e227c9758189131a11c4af4415d82da031c45c80ed039e00940e98017111608fc44a815d05f60bd445688830176226c3418477113e237a0b6c0a7041a07440e981c4818f031c05380ed03a2074c17e83071186234411f904903d622bc46640c7814e073c01281d1002e058418182fd0176133c063814711de225449788dd02da4e6479a8747041e0cd2063c0a7041a03b40e881d305fa031c4458895047e071682488af0f0d031e34f830305fa031c3a4802502c2005c05d80a701da073c0e881d3018605b42ce81c5048608d47f542438d3e05a43d791f701da030c0e8828304d21784121859b25a2252c2c69062850703b411ac1eb1311071678f92e91e6905b607680c3004a058400b80bb014e073c0e8892f11ba4e6443c82111e69031e0128161002e02ec05380ed039e07443db80c7018605a49cc80a505f23cd44cd820f063905a615a831d05922622063c7b70f5203b4445889b018e2252053c0ed02da08d445c830305fa0c1c44d88951106222c0d78147014e1ea43db80c7a54a4c5a053c23502da22e417e88950eb6031c0538283115e224a063c23502da22e444580ed05fa225411f81d503a641da053c1c5046a05b445c888b060e220c0e981cf03aa21f4012801701760c0c44d81af01da0bf444a823f028e0ab406480c702d2029c39787930ee61c943b181d1055e0acca1f81df095e0a2415b908f0556414215bc23502da22e444580ed05fa225411f81d30d8a422a159c23502da22e444580ed05fa225411f88fa855f073c0e881d30ae2) (q (ReplayFast.packedGroup 6 0x50322d8c1970b611fce0cb95b48fab065cbb247b1832e5ce23c9c1972c8517b60cb85ec8f0f065cbae4759832e5cf239dc1971f1d1c960cb929c8dff065cbba46f7832e54ea33fc1970cfd1bc60cb933e8dd3065c9e44607832e496a13ac19704e9133e0cb88748957065c91d449f832e473224ec197133d126e0cb91a48843065c8db4419832e4792148c1970dfd06a60cb81a8851318e433c426d832e3bd41a7424385c20a349fa419f901611ea0cbc19704da0a44921819f29ea360469482611c19065e144849f093a490ca618243032e380437486f71aa6381c02083570832495c33b952b1cbe040ca3782ae8833090c703849f093a490ca6183571aa60a240cb8e0108020fd473394671cbd101e2ee83ac833f090c1449243033e09b42039491032e38041c68786880f0a4420c84071a32350c12194911a36521414f8d2c880f090cac7840688330a441218d411aea3a4c203935f2371101e1218087007a065c700849f0152037c1e483a10b6e52fc70643ed80ba08b497042438486379a1ecc26123aa472a1ebd1c100761cea1a9c4c30976151a19ac43f19690ab62ef82ab2aae4674a284291832e0e8c700428387fe5042136c19707423802121c19707363802120c40527e5071627a84ce834b1ef4aa5419f832e3804200826c832f354c120819f06a6381c0cb821309be55349ff876b01fa48748d587b0833f0904703819709be0a44238819f1bc208746a9943b081e51640e2419f832e354c0cf8e41073e34bc15687510ed20e74a5b8e3e833f09046a98e07032e137c10e893d28764ffc3b587690206487441d811702ce10841f68655074e18243528406832f06940cb8139033e06940cb82db0506379a0cfc2410486354c1418e07052211c40d286f7033e38a42078e5b29c20b0c70c85df28a2212c3c78334833f090437b86e90cee381c24d83d90832067c1eb842109b61954304847708f2337a1ebc19f08320f641eb8421873e350a1ebc2411aa6381c26d865528a2045c30485dd0bbe1d34352878f07ae0e9c203419f88e2067c1208197013e05e46a9803902ce106437b86e90cee381c37881a507160e74365813d247a12ac32a8421164912ae01c81671cee3a4c7418553020652bc9da44218482381c26d86550d4a0b8c7404419a9e6354c23886f10dd2065c0cf8e411c5a0e7c697817902ce0e743658e3f0d4a1d621eccd53109e487420c83d9055a0e7c69742ad893a126c0b38039022a517408182ad1c291066427921d1aa6127424d839f1a86059c01c811528ba040c71294c51d050f66427921d10961e3c6a9811702ce0e7c1ebc2411aa6381c0d286f7053e0b0c6968335aaae0aac92f84aa84870a0c12182411c0e33dc6c28d8907ae36841cf83351a36354c0b394512fda213a1ebc1a5032e0b6e9fc813c85071c941208e0704860a0c67b94f306ae3632141c2411aa6381c26e829106721f143aa833708e20a9420794e1248653cca2e83571c35090e0cb81a500da04e2120c1a5032e04e4144829104820fdc121828329ea364a141c24305060f643ea82da84870a441448241067610641fb84032f86090c7168e671ac2397c6d7803f0506083c6d3424385220a24120833b0832090c3c9842105060f5c1ec4421807e1bdc0d282c505120a4412083f7080638cc7418db51d0213a410786a503be1dac3b48767243a20ec419860708421ea42ec8e1d1ba6507417080fd0539090e0eb82910512090419d841908061e4c1214419845a113492a43d78faa0a24148824108061ba437884710ae21b2c1eb8e7719f60e5c2aa92d11a850f5e081849f0bba2c2c8c6884b0fd65f041eb847508311f5614482910482100c37486f108e215c436597c3093a126c24f8453195233441a18e671ac21774a3e87f323190b6e14482910482100c37486f108e20f642b886cb050653d412097c308e2065c0cf8d8d1b220e5c0bc82db0eb10f661ec8793873a09023c6c85d28f90f661418289052209042018e931aea1774a7a8d9f09d22c2cb638167109635043f5839728fa39d2141c3d90d4a0a0c120839d29ea367a3c3d4f51b210f6614182890522090420187d485070a24148824108061e1c14184e509d20f646a18e93020600fc0b38395023639dc3b9874c8f0f0e7c120428385120a441208403067611341418e411aee040c9ff820d041e49546e242838522090419d86a507b2040c14193ff1a5e083410792551a390f66120839d1ae90a0e01d85dd03ae0a24148824107ee040c43481190e9a1fac14183d88ee71f1c3f58db084831dcc14884710482103c6f387870f1a0104a7087931c4a520c19c84eb0fab53d46d04793a9c2127424d84e723721f0441d948528be03f41f984c30bb212ec302864d0a9253d410694591b051e360d286f729c20b0c4488d591aee35546a584e705561e34ade94f51a8d1e362ef849d09361ef43e0876f0f1e20ec4828af90c0a083407e864d2fc20fca3c3cde7052211c4120840f0ee61e1c1ac8cf28f0f53843c3810106b234023c3d45f06b23452120c2411bce1c960208d5284831e1c12082a51b1109063c38d5d05120a441fc8e4b020638a43b98329038e490ca0e953d0e9a1d446d6876f0ed2015c10781f12d524f6c39282670482395c041939f1ba11e1e3c3878d09d656f4a2c87c50eaa0834144867109de) (ReplayFast.packedGroup 6 0x136479645ef89be13947d343dd9ece0d6c7b043d1933a1b2a02bc62127dd0146028807f00ad0a6e50488fa80af014402b85410791015e1cf805685330c541498793005909ae4ca91c680af25d49f083d100a225d403f80170a6e4fbc278804900ae0c6490185a9234228540cd81930342024c4d483f708920444135829909920a6c12b429989aa15ac443426b8bde0a3c325405792ea17342ea838b07360f44028839d00fe005c29b93ef09e21484024806d066e01e41ee83171ef6494409391db0de218b437684d50ade0a64128885d00464ddc09b83f30816189c02b85f92bde09ac368cbad17ba29740f68c0284d75584ac6865c80af24841e8805700a20e744ba807f002e0f7492884f10a6e17342ea83170de213541c591db0dda15bc1cd93ef047a0834a7a957300da244c13542998532093c01643dd92ea17342ea838b073624841e88051073a01fc29b85b7041a53d4ab9806d07ba422411e892b04d709ac53f8c93182e31c40da984122f909ae4a381b3183603ac3a1874723ee1ed4b91939d0da209ac615494794ce2a14b288a9c92570e74028820d29ea015c1e889212ae6251c9f749139256244c9e994bd0cae45ba4a3c92b27a6195c8b783fd1227244c4cb492b88060fdc4958913931a26421eec01707b92406a8f93da87bb53d49f784f11226255caf793af07ba4e04a5e83df09aa1bb437c89010add244e20183f712560e144898869128d267e5278a4b059629724cdd59f054d265e8059011201a23c478f4991a1fa43947b688f121dd2636272826127fe040c7b2446b940211aa4c5d3812bdd2626ba593bd0a9526165048466896b12d4a0c4981824604424b9c039243a1cfcaac494792e63e747cf8f9b128e3ca2203c32b080d25d61e4807f00a125ce7ca8f271f2e254608184e527fd07663b581d8914b50641534773824e25421c2c77321fa40441c290ea8ee722940b390e521ba1dcc80549579ece43cc45290de92a7508c0ec495182d60b142878542928f1a94b514943ad1a436249fd011210a097487e405780ae083402848d19f020f5c89a4057871623441cd805712424014859839d007e42e485e86a5073e313ca19493789d25532203c0870aa61384203405780ae2346117805080af0f441c580568ee7040ca58450b96522cbc5998965164d0f4602e8513045a234202bc92127de55cc1cd90bf07fa0e7c1ce90b3200a3d7402b81c7989e42f202bc087007e015c89691350206059c3b995f880af021c01f81c709ca154ca2287630ed61f1c39f977b015a059c88d906b2252015c28583d092074224481922e9267158caed492180a201fc49048ed84c223b2497c6f90dd619e2495d0091fd6142c47543d784c20f5a490c051041a08bc1c5839d073e0f242db8fad1e223f444888fc69227439c7b79105122309842a992ae86530ca419690d091fb42c482a90bd0392142c85f88fd2171243e2a991ba921b03dc1844907a01241f412d8f6092074f1ca724901854e1bc4170829c91cb23944808f9304b6425a480c25d04c23d4247dc56907111196232897091df5f9c2a4850f23b50c7eb85831e91b32fdc5f28baf180a25945e048a5810e059c01c94ec87b300e40e6c2ab03990bae504846c80b70e2c7e3405191f60f242db838b073a0e7ca7a80511afa34947048def238213941ec405191f64fbc1cd83c90b9a17541c588d900b60074ab98051111e1134aa48621031e102c0c4846d0bda0fca028d4f5073e01241ce88d900ba016447d839b0792468400d976d04aa42242ea84f10a921bdc28797e124824fbc1c5805b003a0144ab9890105d60b9439282a7026e0ff445295ef21ee434c7b390df201e429487484e5065223ba480c2c5053a0a9c20183af28e51a8618a86a1052123f68598489216923ee03b88d8875b0ca41d648f18206059c01c87730e9a046a477c105139923b604383d691d7405c80590151fd6404480681c9091120860d48135081512d62e394c4891313842a9832b08a6177441084b50fb61fc424443ad8bba138404380390aa60eb21c2c1032949033e067802d07e602c45008385013923a6790902102ce3eba473c38508d12396792903504be3fe2471cffd1e56097c82048d98e964fbc46c8621078e152a46fd10902023f5a46ed6f92ded23663a593ef009223442638eeb0a1e06fc46c854b089a5524bac8679132a1c7c05894f5054e0c24170838b13d523661e3874a91ab05640aa802c91a31d2c2789330919b0f9420548c389e2230c024838b07860efc06c80809187169cb1248bd889a4fba452d7712e7e2292218c43126b522e62cd9632916f06e40a781a901de05e245ac193260922ce18b8127035122c638e854124e9033606a80cd079122b638681b500e6608a455c319025206e4415813900fa27f2454c1bf01a206a21c1c3db070522962788548914313b4b26489f924a09fa012c5dd0049226e2019410912b0bb40d44893808e5fda3f9c63d089619e215dc0f901e2049c93281a913b21fcc15d814f012e057a445c0970351221634297ba8bcf18ac44285e50bce1734443c5d505212216b8c862a910713940ed4197832e3bd243fc197143d21f60cb8c5890a7065c429485f832e217a2aec1970ab911860cb846090f3065cc154875832e4eca15dc197057515f60cb857c90bb065cb1d484b832e)))) (q (q (ReplayFast.packedGroup 6 0x3eb47de825b1e213d2e80390cd04c23d7a7a2cfad1fa20984788477d8bbe1df26acc3c7002e3562799d057041e401a18ec31d18660b3463e4f2b82fe0a9a11ac0130469326eab0870719353c9e8578f1da92240125b1cf1d22352d3e5c08b4f16c9042e08581a882d314d438e8a1102d12d6e68f820f1af90ace1598cc095e71c7433b4ae195e60b345704b4b96b62d2c1658b629df306bcb2b8ef90c622d42790c4c90ad636b41484131826210da6acc9a31ab10cd62228334934b162438c89a5133a4d0278ec357226503e607c80f103512c2e585829094331c7450c4ef5872e0e642074eed8b525bd276cc2a705fa0a72765cbb717a65f1c5d44ebda18e5244807497182a625c2680d3371805038e3fc80e292e306744b881511a0134b63768d2c9d6b1ba41f84eb182aa27024c5c43d13153abeb6c8bdd05922efa73bc3151ced3a8680f912f043e3bb2749c649089d38369478be293eb27f4706492193ea18ec38145a38b4616944904e838c463a0a255cd1f09553a0eb0a89a29d032fb42228be888331304264864b083139de46a88869ceb28042344e3f9c7e317662e8aac9ccf5b94b734999833202744cc4e5f89ea18aa72dc7072509395e17d91e10921204699c88109c97311487d4e4586ce3b62720c371061138fe6618e3f196d2d7e5b38b9716be2acc38796869c7f11cc23b8b0282671924099960f2aa61352642c7870c553116770835f21a9237646e8445087e31141648c849c67010c7904e2d8c8a147a6a5c12d1a9538a62d497029c4b42bc85990b9213a42d481890049c47405c12d908a9c3b5bfc78f414382863b5a555cf5f200e096c83d4aa7956e2a9c1658aaa92ef25dc7f84e1b896e1304b1881e69c331ba42064e1584ba09847aa467d8cee4fe433e4e0d91aa0c22703c4b7098618aa700c09914020e226fec03305c537de4ca813c9be715ac1294de78ad60a426f0c66b0e3a074ca0986a10afa15ac9b74dd98e3a28643fd85d70cee374e2d1808896db3cb412f8ffe928f2e64b388b6c832f065c4a381a88eb326ac7d087589a4b349470482611af9374618a82e109360a9a6e6c34b069a12dca254d07853e341a6e5c25304a212e400981e6912b0c5c44a4dc9a07a088475e4895826622548df4b5996b22db41658b9e9b8f423c6e3825f1fe9371e790825d1e9937161b28ee49b6b0a7c1614db1ad1e43326d7c943276e5a3c1ac96c29b5b143c3254da3aed2094a6d0d0fb2172195487f4d9f9ed63d7c1ab8f609b333ae48048359200d364e809900906ae401a6c8c9971f593616a078d8490ab3f3c42a8fc49b1b417487c82ad21493626bb8820a9b0b371c9d68d249b0741ec7af825f2199270e0e789c29b03140c2838505069e41626bdd079217a097c7ae4d7980823eb26bbc4e51d9535d651092fa9adb58d41844d69812e562a6b2c3f72821034e18c827d04f215f4069938a9ac353d409f473b90521dd439d4243854e090c1844aff8f0e2bfa6aec02304a135662b784d49aab475c1844d538e7608c26a6c09704ad352e1ef84349a8f13b468c4d4389e647ea331c70b0cc527beb1087b1816a02c44f7469989ce13acad690468d2b13bc35987b085e70bcc34a86988e77144c39d4d4189da5d54b8986bf0d6a1ec2591c28d06112c5e591847908e62c5a69bc6f50dce19e2697c31505222c4e20c8b129a5b15bc5024d298d2a0bca4f0c9e110b9348e38c94d09a3b19548484aed88f22bb268dccf7061134662ae8590997715ac65d4d15a832103a683c69b2b2d34062ae869c99f71c642eb4cf7853e0bcc0ac815513c933ce2c785871441133626684bf0b2133962c0808f05f60942668d1bf26c132ee1748252996b17b491b4c658e3a3192657c19706a106ee0dd81788d831adc3604c8da86a064c6464c9dab920faa646d5df09821cea638c4df1bd931662439212987f28841484c398dda0b941614c2b80c208224d7c01b135d2f965f28ea106ca59ca60dc4c3246d305e2d4826701da0c6438e863905212f967c38f8b06be3a7a589c69509a926be00889ae96174d0432284d481cb569c072847319192c263ff80e294db29b41658a7a919711cc4654b0196023e1c1ad8f8a96030d847c64a6b94d6409c1ad902a94d70d841aa903287d329ac53a43e587d20f942274a6b951e0b2c5354a89951211cc5484aff8bda103a57ec60b18c11a6634c84d495ef48bc1d446c18d820a42558c48b07512a166608cc908f22c1a533c87f069d28965128fdf1d6a0d647f14a25944a0d941ab8eb0944b3abc1af8fda9443191c32184d4943f282450dca0108d9285e27d8621067d284e12b8a0f89920a722b4c5690521282e13380ed05c2092c503c089054d21d680c902306ae406a124c26701da09bc124887493f7594c13c49e38ac613524f0c2e70351277e35a86bf0521276e2f9869c93af10a414849d387820d3a2d6c8b504f910c62d682fb04ad019e0338430939f024c06e49cda9ba046a4e5c357223d271e31c86769387078c4f049bf811a02ea4ddcc6127bd26de27c950e936307a468f86f1057a157426a49af803a27fa4d5c6ed0dc619da4d3c1b91055263631c849c90eb265443a49758d721e1a4abd18f2a0d251e215834c92570f041a5492181123182489d4bb0cf613d431c4887826e04d40d4462d93fa06a22f7c5ef1e5e) (q (ReplayFast.packedGroup 6 0x9b24ced08d0f290a6e14d9239025212f409f43d1a0ae2414860429b8baa17449f0922d116a46841e8923b053e494415284f3027e50544ce829a97072f6460182cb17750a6e14d8f0a933b48b41e385d50ba24f8445a91a107a248ec152829f0ea64944279813f282a386c14dc5370ba217342ea83c7002e0f0414d899d05fa55e414891d7089e0e342149341084e3564a9f912901062e0a14dcf93078e005c184829b05ae44a488b911e9c3713cc2a48a3b154e144470d80a524163d841ac8f5ea47b0d6474d523b827e10f4a0a83c504625db491d84ef054e576c84491bca47723bc2a48f0b0dee48d665d908887a30f1ca7185d1078248c41d188b5234204fc21e882927c2175400b923509e6350cb138537054a0a7c17983d1061148d61e282312eda478c6d791bca45b48d4916429b869648c4214844900360a6c14852359f8242bc152829f217e521484e522d827e0f148028fc1215e047485a969b084a0f04bda44bd83720f1c00b84bd089d01ae4ca806aa44328848ed5213976e2fb41658bd2895b56442565211932a48e2445c0931115483e25691d51105481600a957aa3ff02e40598994897b26b409c43318caa136c6fe402b897a00ac19851f98d4a242a8f9c9f923ad47c62138460a3d30f1c00b8dd89d9b0f040cb4ea1878e005c4904aa99d9a086412f8aa88c7718ec750517f85de45fa5d3d21b174e03aa14dca09053657f28f2cb37266e2cb28f1ce4f23b33b3c1d44753a35e3fa410a8ee71da61d4c75651d18aaa36928e6cee121aa0d6486451c59ed60d9474d490b9216219a5c1c329222e415c8628b831f85445e1ac8fc521b65214850504f9fa23ef412f8f109dd3504c6f3936e9d4f293c99b8a58897b445c25e8ee8933306844cc4aa99d4e088410a904e92eb25d4357887f0b052a96552823f15513d5e59b8a39165e2a8c9cb8b3c9707040c7ab47ad97062d945be87ad147d46f65969671166d242e8de890aa37755e418451b788ee337a397c4790e5d1b2636492d2967f0b2c59f4da589ca36940f051b18f0e5ea28d7ced7042a415a8d5c3c11e05469692a88eea347154c4dc4f0b9d5e3c2a8cec52f180d0cce16a833303bd463e29a8dd31a6d46062e8854a9b970bd46e5517f8ad61a72781d7731e053bc61b38ef080cf019c1df5179966e2cec59686ad165145ae1a897312aa9458628883bea23b074c88e4b7996fa10fc5bc5159878245620a0c195034605028accb3716522ccc51c87e7165d40e61e09760947728ec5224ffb8a2232ba794cffb1e52097c81c5157872a44c28a9c5b32322036cb94459f8b3e25828a4c6f709a944fe51082c49e073dec1a595330a320b1274cc5b31d313a8631e835093a70f1ca7189d29b933a846e4821d1e053a6606d827e8433086474c8221042a3d0a89dd41923c2596289cc5132fdd44be206841108fe5312896c29110fe192a895c2f50386501a894ced71dce3ab4a428ed2a23f433c7e19207213d447674e8088a00313c43ad4f83ac3e465a798cee51d72098474d46e19e621b848004f3989ba138c89b4e9d8ace15ac24d42199f063a7410c8f38a237041c14e460985da057a301c609095e180a88ac473269634d4409818310024a1a781c21b1e0510ce9b08065a36245ec21984350a360192874c5770b81437e278964ca1a731fc23c8ae89643132459050d1a292524481f417582ea0d4284bcc9908e6322a28fc5a9078e005c2c280c71442080428f50939596051c5e4487b97a621ec5f450918e221c14661508f9e2a07820bad21510fd05c60ba81710351423635986f6a05307544fe50278c421042085c17302de06a2083c107021529ae53590289f1f1be437586768377054c0dd44839f1e409a0ddc483037541b627a855d0d5e1642835c355201141568818fcf10c242a2826d2b921f5412e7b59049adba440a822cf7d20f1410617090888ad31c5c33b45658aca15a27c9cf93008200f4788503d93665f4281ac21320c92476329891ca06326447e84f1580863c527c7c5311f1e325a813cf8f16d1408e38b89c6987f0c5c61f4ff59fea432c8818fcf0ea642a280dcd4f290a377212cc2ed04b20a7280cc56b10bd3ffe948922f23213ff631f89bc9ff3010c7c846478c8e4b927fac2171fd3414c82b8fb70ea641927edc4c10972151a591cb23054d3c5601d803f1e293f6602f955c9f5f53941d44fa79d9e42221f0c3e113093e8627b833e9f3f4fc430285dd21453e6e10e90109f2f417c87d821320212c8625d85909247248c55142b7856e2c842988ab48ca75c3cb3a90bb0ca642fa491cb37167a248c5954f95936609f27c9cf5f00723f0a7c8c03d1e3d3e3e297852b16d5316617d8c589f1b42dc13dd0af06c242ea068d3eb00ba4fa4068827a9f1742d47ae90b3217223c47e04f8799e603de07b89de8d431c7435049bb8a8226ea69cc4751a71132e0c984ca8033162400c4a1d8b122872646c26f19191ea627287a893271c2c4c94a15a7c628527bec03d2a09279e32489e6934316244d04b5b96b6377a4b0c1b1241d0e0e34b83829187230c02848e782b6239a454c3191151031e36780c6825b04b44b046cf878e005a2c4c6cf002d160e2c48583078e005c26a44ab83d212aa7b3c49726e13d5e01993d699b71c2c66d4f558e165f7a4ded60f13793d461fc941e9e9b) (ReplayFast.packedGroup 6 0x10141fe82a10c4e0a9446e88df11ce0414676831d08f24f445ac48e780f6237c0cc807f078e0e5c0588469132a2c64a9a90f4820b3dfc80f9127220e3f5408288f1294a455c89048df825225e422188e7132923760df813d024e04a409f807f127625ac1ce88df1d6223748794eb1ac7a3f9246fd02111be44d47eb94a51f012346468902099ab408488491331fae5c44a1d4ccfac9a230a592cbc316492c360ac8eb088872c64667844319aa2c346654fe59fca457c81d916302065012940c5b92b6502be2549503102e2d4442b80aea4ff06840888a6ca4f711dc23c8b8c95332a6454e4f5984ba3d6293ccc8d10b949be38384a8a4d729e453d847315013a1e59a8b3708e62cf2576caed1d0d49a62b0809c8fa71f4c80384df21950f7eaf890128263008c1ef8130a4cf07d49b24bfd980611d45fe520b802e00b490580baa4c34a4c6158278a4b71ff451f4f67828e3d9a92cc08b01b91dc63b890cea4af2f4c99b8be88ee33f0c84f8771200d3296249849709323292929c86921d94926255820aa487132c949523b84de273a31cc63915e548b61d0838f08d1482e4fe811098b31adc62c473b87da1cea901c2b32ae1096604b82589f2b16247ca415d8b120572269c71109a5349605993aa991b36146924a19833632324f8c4c71431278e0e989e29297005c1e389f0922f005c1e3894a8dab005c1e3891681cb1c1c07242d98daa0b6215dc2bb2fcd34b637a8d2c9e43159c79046958d7a1a5239dd4150e7510c6218963e8533075414c49b183aa26c22f3c4ef0bcd3d9e1878f6699db5bacb7447618b2a165c3b04ce7972211d45cb4b25980a2fe423b8aca963b20ec3014b1999ce2c74592847316312666510899898af308c62b8cc9253e33124a9c03b12a533a65d2933717550066b898b210031339e676847908ea339a3c0c4270f01190e26186432c3d27a649289b3233526664cc89e8992f33a499b8c9685671b9415951fb822e49cc30151e998ce15141e251c5836a579a8dbcae3160e0b2c5745179824e28844f44a69859e0b345344873a10a21cc870474b80ba1d2a554d17b23222aa2817d0db06be3b9a7a4cead1f9e0d7c7e248599f7a41fc7a4908111e24212122c24510b202147b14d2995122a2a13bc9a104ee066c6944a2fa1b60d5c8814941945e250481784db2055456680889c9219137e66f18df906c23812894d42103b5423606188a29d9b436cb9a8ee69d8f47147af4b4f969e50da750d6af1d420d8cbb54ea19dae0d748604e5b9f5a52447e14b4fa5222d3a06bd73101ae036c1a64e5793424bcc70d4e3fadaa43ea5a7cb4f2ee612dcad04a05940a4e02035c06b0059386e492827699db46dc6764de1836212a262ecb9f172e11e455b426984d212825bbc03700823aaa5afc38f23212d3e948977313425c5c13b4b4b924a466a570d01121f6087c7704aa98dfa080cb7a8061077d2a9e29597449543166c4134a9988f22a82536c0d51d8d28de083884a945f250427484df229925be5bb8b9c91c331745be4753825210dc37287529103054c2344759871e22023a9c6ed0dea2c2a2f8c1b526490ace37686f50df22c2a131c335056508663a98219027e2384750826327c20c240dc9239033206840d18ecd2d6d098e3a988e104720f1c1d2821905ea0c54750813f089a112c21e8263002e168c38e91bd2d6e1d6417d83150cd20a9442f91e11cae0ba42f88e3f1e9a2aac808811d21d51d661e0875892572c0c0528a8a91c308643a991e88f07154c6d242638f06098c1e247538ba208642a0813f0ce219ac226843d0f061c74bf383c7002e17349f086a111c247f4a0a801510961d4c5b28a3f30962df2470c5cd11c2086409f844d08965f9c1e2866b078e005c3508541125615f4692915892572cc484480d31be5238610c8541027e112c21e8535078e027c6a185cd12564f841e28de1240636bc5968a39166e2c9c47092b48f0748b4b714781941211ba25ec4b30af1086609f8219282a06e441488b5105612f218ecae1154d0a6e18e8b4e843308642c6829b04321e0438c83c7002e5a7c2eb89ed23ad1e0614d8897053608e410c8471027e10f414d9129078e4f8417e87810f05232e5d2930317a1225e3fd91da8f0747ec5af96e5094620543ab8b4b2b962a9a3c0d6c904c70a9414f875284330a6c11c813f087a4f8470d83c7002e5b8c3c0858b0b0a4884785821923f6423210cc2391e1615c409f843d2d92086457080a51052098a3c0c29b27c25b8c11c813f087a386c1e387fb23b63c2c4b782192dd62b8455480a508f259c4540426383ae267c536878104c608f48bc8d6d0d021e0c51b8a2d119628ba3c1c1b10f0611e454c4783a48e396c54047818f021ed43c1881b14da4e7453f8a81112e28b2570cae1059e0b2457251fb9e1628ec0528aa6a2f30c2434d917894db29b454e47a3836a1e8a8bcc8291ad925be1e3813f154e28ec8bc8b59087a02944b74aa984322aa418482e124a25bac9238ae1014a29a41668a7e9c370e9470d512985365b8a70dc29b0472386a7abcc7918760b2c6604e1ba82a0f1ca71829b1c361c641e0969f14ce5ada70dd3e1027e10f41e3809f05360f0470d87fb23b65b8c7ab908d96b225be5538a3b2dd2197c3d1818312dd386e14d96c923f612dc4e996b68fab04a43ea426d8776))) (q (ReplayFast.packedGroup 6 0x1a6634c92008de751b48d646c997820b34605462f8ce2152a0becba9176e05f45f645bf9ef65f9c22742f385420bca263c2cb17a10bb65f4967117a506ee600852b1805025e04b810705da284a077c2b3087502be26380f5015e16fc26380f1037e02bc0dd868700fe03bc1e3844d026a152c31781d3039e00a40ea84d1199e1eac1f9908902e2103c36284cc8c5f131c03b80af00f63baa263c0fb016e02ba067c1252ff20d4426389ea815f033c07a80af037e1dd22c4d1670b124534270914a8b13136426d914e8a173f3c1b28eac86530f0c6e696b6832f5574b5b40af819e03d406783a5019e18bc09f844d087a20a445a81bf0d0e02bc18980cf01de0f1c285854b18ce1ec41e181d30b12065c194468788925ab2057c0cf01ea033c057862f839e1ec2057c13f089a10f40df8cd901de142c1e3854b18ce02bc18e8ced16aa06c4b5b967101ae2d043178b6a8a1704fc22680cf078e4ea43d8440588ea4d521d8d3612d6d0ca66d7850b0761080e1e1834a81a30a7c08840cf81f601ec06880ef078e101410180cf062a068409181290d925c4c59084cd147a26540e29268862b06fc09e4203837e4d62067c3150386034418a831301f603e403d807f080a39b40df80f11056048c03b80ef0406262403683c70786033c838963d27a60ca2067c2a51b96033c2064405862a0c4c07d80d1026a03e2194c2470de50c5607d80d1062a0c5c09380f8862b03bc19483150742409c19483c701f601fc06880ef07861a1c094953308091a1e1e3807f0a9637e407c4315865203ec03f80d101de06fc1e380f1062a188433d892f1c320d4c4158a3c862b03ec078832900fe034407781bf078e0c541e1882b298610162a5967c865303ec03f807701a20f1c21e844d026a152c4548203065245cc838917301f236148de432981f20c5637583150651041689782a6819f073c0f384bb019d0346ab3807b00fe0344b7e956701a206640df813d01de0a9422483c32986041421e83c700fe55242a5829f039e01ec03b806d03ce27d425c8939038635a492f84050d0e48247fa86f3964e2cbcac487e48d0f152c12397ff1fea19545ba8b8916922d5c4b28b96880b152c2da42478d0e556a068d56700fe06740cd819901de06fc1e382472a920c0c17a81c3027a152c4f0843d01a215c4b8992e520e20e841c78923080a3d3455583f9056a265a068c199037e04f4224819d0336091c0e189e1078e559c03f95490a960c0c03d807701de4f0484486e5199e276484483c707860344a61854b08020fd45a986871cb6440c92990128d0f56048ce40d1878642241e3854b075202644de80d111b21a1c838927b2ab64342123d567048e1bca202c1bf027a112407782a7080a103a123c3c7048e0754b5e84cc848f01ec03b819d033606fc1e38b0d13ea24343138f87048d1bce0cc81bf027a11241e3807f2a92152c03d807701de0f0c37989f5020b189c24581048de7074c479908912d51a1e55d8aa315962b3c0be8abc83234d8413f8e99032118261fa83e31f5d041620783a9021a0412231c6ed0dc641b2082c09908c61d12077c0ef016e03bc08285bf891a0eba082c1bf01de072c03d8077020a0ffc2df8ed0839704e409f83ff2a6103be6a6807b00fe03bc27f81e681df04141e38d4d00fe237c07781cb00f606fc304813d01622652304c67b03a241c448e40ef9a9a072c1d380ef00f601dc08281bf0b7e0a9c73b80b1005a041c18986eb06531bcc8dd41cb9a9a0cec03f81cb00f6079a15bc3171166041c3044247854e3cac51b86bf1641072e6a6807b020a06fc078839b0716072c0cc81a3024e20842df82a713d60b84a0c41cb837e072c09e4245a9865594322982083970e2c1e1839b1a9a03c41ce833b078e01fc46f807b00ee041419b81bf01be10f4224844d07ee530c2df82a71cee39d40e583130606070c083885d138242240418b53048a0adc5e195e111cd09164768f9b11a1072e153828100f601dc73a94c300fe01b40df83c7121a0c2434f924b1c2a07a49f588dd0352041c98689bd028a18244f4808321124b945a98bfd06523e2c42c8503195a072c2aa857f239e20c48c98247048a1a1c16e87a50f4e1f443c492dd1c1938560df83c720e260145a99279211135361cf80fa99ab4d8411b4a0f85c2283caed4ccf91e623da64bc4df09b613648234bfd9aee405426c901296e33b8c1ae90d68c13025c30448ed91da3e8a5b6d3c7245e095c34b846691db40fc8b288ed22b92d4eaad958911cd2d16295974287632d145c28b5307622dc24bcc5310a5e325a057c0af12f2557cb8340af92f25b9499b8483015e2daa4bccb9715662d9c5ca852b1df125be84d8b6d1c2a426a12cc1a9020e09624b5cb3b166e11148de48e7a2b645447f188692065237e2788cce880b506c20247ab8f56347a15bd58117fa0ada3d5cd7d1bba353c3d58e0491bb01fc9f4923f01a222a42608d4c90ef25bc93d82b6880b0754a6281bf07c621dc4e04105880a100c08280b7075d041631083c709f6100c09f807f199e06fc09e81270252066403d893b080a0ff446e82a10c4e0a940e1820311ce237c4b581051fda0e741c593d308d23a1a4b5c3a7072e44ac838846929263a1a473ceb119aa3fbc81f820f20e5237631083c709f6100c09f807f199e06fc09e812700f6) (q (ReplayFast.packedGroup 6 0x1b6c2f08aba862f2b444b48abd034a2b1caea8abf0d0a1c440138a2b036a571c40f87b9138207048df8281062e208c56788130f422a8c992897b15762b0c06d82dd028a20aa0d2c969157a2b444118acf004e28ac0da95c71032210c40b885711724a9c4c98abb158617ec2fe926710462b3c0138a2b036a571c40c8747102e1f4446288c1154601ccb3f80e725ba1d840d249898f7a0ce24b6c2f526d625b455f496990462b3c0138a2b036a571c40c8843102e215c3fc8989158e18d41a0896905962734560496d92da4f9a4e6c027145622e49538abb15860bd47ff498982522b1422491c90385208e0138a2b036a571c40f87b90e22208cb918ac090470c0c0138a2b036a571c409881f0f72262455e88170ff22b4417a8abf0d0a2b440e0830f10021c442498abf30662b1c31b863510460d042cd859915762b0c8c8836f06fa2b245e192d69313262473689c0931318fc4c449c19582009c51588d715a126962ef81011399265e8be8aba93135d64562497b8e224a8c66d4979836a59fa4b6c59b1575259678a8f9092774e8499349398c4234da497d66712d924762749128921b42bc4e490049213059c4a948fba7f6335247bc8f715662e645c283db24f523de47b847908ea2e2c1ed8b9291ef2abc55c83db0e5d23ce8c180e68027006c0098081804e0202476c22b045e0862473c03b03b9237e46f85b305fa58aa46fc3c12a1d237633885e691b70e3c55448d9802a007404048d18b96269245bcba1176607b452548b380b20372454c4251c5921de15a8d9086930d2421c479b86c61e6a42cc39d2d6d1f9621387a5833649fa3cdc3551df919868678ee706ca440a2fbc6e50bed0ca638683288c8f3714866450b8b36198222fc56b04a9102e5f5852b17d90ca63888c0686271b6cacd4293997609cc14841f380460a4ca9041c3959606feb388ac0829f34045ee40fb96e20d6c72240f988160e6c20640f192b65c4c17540cf8de245fc14840b78a163f0a057c4e109b2440a03fc50703e501ee2aa966880ef1d0447d86ca804f01dc0d181bf027a009c05b832900fe10f403b8313015e0f1c03d8b5b191a46f203dc6eb0df253d444986770f4901de01380b7019e01dc01381bf078e236c1a98fdb0a9603ec03d80f1029e03e496688871166224442c82fb060e13bc04486670cda58947ca829104a6485422f89ea819f1e6c0134077804e02dc19480f100fe01ec03b8027037e0f1c32382fb060e070c0a7888701f222cc415967d285a45eca888db9019d073e8bd95108387074c0e781c3199d191e01380af067e0e6c25f9531116d0ca607d80b7004d0c56091813c85770afc32392fa816313949679444804f02c401381a30629009e05783c70fca01ec03f80f501e20ca42a583531fb6236c4c491fd057613bc333866d004e58949108f95052241b491a841485771f9403f8329016203c41e3854b11b603d469b885907da224415d919a90b334dc03f8989037e01ec1e388db1bee47f4057835300463f6cbf39805054e3b6414e8f05208210567658b30865302c40df96ad0fca607c3f280f100fe02c4057832902524e049d78641082a23cc48443298fca03c407a807f00f602c449d80af037e0f1c42c9411073a461c27d867b10ee22cc19482472bda43d243bc4b7041241c4c1c93d316612166058967c8fcb02c409f47b190fe0d423d5cce7156d198e92786628f4b152c18b831302fa0a6c71c44cda0363842163c54b02fa0a6c85d41c3899a42220bed6e12d7d03de6e3896f042e08744bd40b1816201fc03d8077087a02bc0df80f101ee073ca7a8893249a079c73b84b7097605f42258e6d1f1e50b416387b1038616d2163d4f500fe01ec0f395eb096e073c92f92e505764afa0e1d7e722363fd20bec0b100fe04d4057844f02fa4fac1e187aa82fb0b1c058807f01ee53d405787e50b7e070c0be42c7816201fc03d80f703ce12dc0e780f1026a02bc0df844f058e4fac92f92e50f5627648df82b725210b1e058807f00f603dc03b80f1039e39dc8b9889329ea03d409a80af078e16fc16383130606070c4ec8dcb092248243d296e110ed0b1e05780b100fe03dca7a843d078e0b1a20ac0af037e276475a42c785361ec44bc90ba81ef02c409a807f087a0f1c07b854b0ce2262416380af05d90b1e03f83c706a6152c07a8c8d01f23cac16397e70576009c276908881ef02bc20a80f71cda208621e82ec81ef02c420a8e6d01ea04d464680f91042074458688dd057618fc84480f71c812086058841520e239b403f843d015e1ec65be967116c91056058807f082a1ec418993eb0fc91ec61e187b08fcb0f1c12380af0b7e3c2c85d47b1816201fc20a80af089e04d43d887ab81f203c405787aa8f6341c45984415878602bc05880f5026a323407c844f01e201fc1e384150f570744bb98b0d13b223743d3d7d5237d1056838841486530e748c39089097235a2101cd53047502c63d5844b01f60e7c3d380b11a860ca2058c7a7040602c407d42038f4e03ec633820311ee1ec2101c0fb073e1eac22596b701ae080c2608e4f074a36c4b6283652d211eae05796a6882b2df45b78b81155a2dfc0d884148f4f27bc07d47a59b42315a3c4d21324ad1426bb996b682fb2cc40be8be8816b31fc62082cb199102c60df83c7016202d43d895b10a11) (ReplayFast.packedGroup 6 0x16e0248924800f001c7d6924d27f23f4c0038fad191a3f3c26d94eb1f92177419f83ff1f9a353c1148fb70392141c02d8fd1072a0e9c7e38f11001a156c2a78fbd004e07d4129939f2bbe0564443405b8912016a646c22f1185001e003820d195a230c7e74007a7f23f4c274833f07fe3f34a758fc9191a3f3c02883ab198200ec78883a7072e3f447e386a5000e4654b634cc19b4e1a941ce8fd0991b4fe47e984e929d63f242ee839f1e2200ec0ef8769107632343024cad843a3f02651c0271b51323632a8fc098af007400a80809883086c9ff4b998202177ca6f49138ba2244a160c2c1173102c627280b08333066c0cc4c17915e45e2424c0db109104c600a813087c3130c1f04bfd88be4bb2091c123298d019e37a8066869319141a44bef80c248ea461c02711852fb60db802723892f9e1748dd0978708348f44bb7a3e232d24cec6bd1339147e2c5851e87c312ec1f049758e3225d222bc68308e6115a5ccc63f03f5280e2788b0d00a20e2c5614611ad3e0f1c00b87190d96184450140fb81f65b025c5c44112c12e263e292070eda400c85594b71eb52e16b8f823a886b10dc21a8519069d2dc6c168ddb230d2dbe0d28bef08f22fa25abc1b91da12d560759225060924ee5ec8c0512762f22074d3ed01d1072e0dc81ca94930a9cace9418938313cc4e0490f804e28e227bc027149102c60439445121e154c13084f708ee02c25a9c04901012d262be813e963b26bc0404b17871a4642586c3c100a1241e55583df06ae241a568c2330956596a567d809207d2b3686482b520212b2e0cd819302f12b26a0888ec958f46fc4d88f7a858713b48d2419183420b0c6154063a6c23a640318190958b2c5c6754ac3ac0e45842a14ac1a86e3622097c12f057d2afe059802c957b1c7433c4abba0223da413090fc95671354557c1fd24412a8e01e952695230104a444a67880650224f4c4ed2e2627a42a14a37ac9213bc2f489a29457045c93993f0935b009c00b89ac942b2a2c9ab8a749427009c00b91fe9423472c4fdc087268d27be844841493d319cc3358d468ffb0f04634419d984a330c66387fd152106660cc819d13c10fc650083f083d716640f549d98bba1812398c74722f90de6386844500e61cc2056d1c10ed61cfc3b187c70076154c043837925a202b422895228fcf294c5db8be917ce1f9c5ef45cf935a5ec2210c5cf09da0f1c00b84210dee28442a449d789f6100cbc949cda3722c743e049c184561d6a4cdc21b0239265e288899389de513a4b6c54b24aa086218cc03b043a0c6425992d092d3009cb864965845a257602e8804924b017404048c39cf2230a462d1a9022d09b60b384f681330264443417382e609b408548c1808a564c11a80f30e49229e34292828d7713bc33884012f521aec35887872291215e4fb969e909306448c84823808a03d439247cf8d9617b4346868b14191efe4b283388e43464474c85b313ae4d822fec7bf067117ee85e8f5d208a42ba2f6c9ab0d9513de01d943111cd12fe01d80351d350c66274942103bd082e390927480cf068403341f3897e0c64013858b09ee13e427a84ed097612dc1d083c90b1e04fc119805d0bda17ec10592912ade07cc15345fb896e13b427a84f909ee601c2f6c2330ae217ecae684110bd917ee09f805d0416266c94844bf804e0e942c584f709f213d427684b707420e3c1e485fb027e08d433d82f50822601ca908aa9252241c425f9839210517ee2c783a1004e13d4276867b063213dc2fd841119822a3c5838c7d2eee33222fdc4f509da194a2f6c67b0ca6308c63e8cc525e22c1a18cc02709ea13b433d83a1063213dc329841117d912fe33d92e50ca641c459d43198602163c2c584f709ea13b425f84b70ae20e841c7867b027e194c2088a8f199231f466288d7036621243da88a70b26166c4218ca3184643a48c880db135e05f4455942c862f13bc14889f919090ae60138047045e5c3213bd0b91f823d74857909d10c242fa0fac1f513f616a4112d365079107d627c81f5008e013c14f82fd043226dc13b41f589f2089417e81f4844b13e472b8319142a09f40aa81f303420bf44db8111044a031c2e985ec844b285427c8e5703e65bf417e89b70ac60ba417d82a526ca14dc27c8c1705fa007416b83a506320e841ce838f0ba6299c2e38f93223e16d4b7d8b192cf2415432a835721b507d62d49610838709149d741a5958a06940e18ace834b17f45668317158206940fa8027145608942fd8aa305722b0c3e785212ea62aec09f822d26c90ae6411928c844b17f4566831715821c4c0138a2b03ea08944698ac2844b009c5158317158206cc2fe8acd2cf61edc3a481f5132e1ecc3bb81a505722a8c9b281e9044a208e2908dda8573009c51581f5062e2b042fe8acd0e264b040c381b32cf61edc3a489970f661e5cba68abd0f9e148426286db057207a49b247cf834a376a2fec31715822b2c38a8027145606cc0fa97230f6e1d2490d83c1158517ee18b8ac1034a0b2455e85fb059e2b3a2fdc63f2786390218bc1c32b4507d6036813f034b10f40d28aca83872b2c22281a4837f07d44ae812b0f9e01f449241a5834a2b349f081be834b070c1818969157a2b440138a2b036a571c40f87b9102647dc3888493034a2b1c3248f7b138207a418b896d2aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c00b807d00f218b260fc027002e0eec02f862c8f373bcc60f83610f35307e60f835d06b63bda60fcef122793076a7a82a6981f0a041534ba9941a48aa531cc1f175239b4607967114c6303a56ac129238d298e5d4843f183a18f4094843d004e298cb168c252eee471c56a4ba99846307c5d493e1181e308622296709753308c60f8445184238146118c1f175214ac0138a630e1a477c40c884321d20c0c6124e05ace2303a6ffc02d07ce11aa6fec56b10bd2bf657e898c9bf315dc94c4df78a22262a6fac4e5293537be0fc82c09bcf1384b634cdb9d6e336c7544de3828e0b726efced521760d7c8584ddd834a06bc0d68a4e97bf294c5ef8bd325f22faa6e8cfd30caa3f3a6e6cdcd041e087483a4dcb9b96083c10e8f429b9b410c10b8ff09b973cb410b8f1a89133ed4020902a80af015c24449e980ae27a20b9c05702e5026602b80989117015c445482380ae208a35dc0570d75108602b8420862f015c18b48c180ae2302390c0570e41234602b88d08527015c14947b180ae1ec204bc057012d033e02b80ce8407015c101425980ae09623a9c0570ea52ede02b8bb68fab015c3ea497580ae25d24cec0571339371e02b91b082eb015c0ba4dc580ae44b265ac0571969370e02b8ffa9a83015c88e4d1980ae3a72083c057020d05c602b8170997b015c68c446380ae118a085c0570215159602b856493bf015c4ef4caf80ae3c82585c0571615321602b8c848d83015c360469580ae1a525ffc057195d2bfe02b8afe910f015c4434b1d80ae35024d3c057134d263602b898c8bcf015c2f3487f80ae21fa43ec05710f9214e02b885290bf015c42f455d80ae1572230c05708c121e602b88788afb015c2be485d80ae2172425c05710951e4e02b87928f0f015c3c3472580ae1c92415c05710551bde02b86f68de3015c37846e980ae1ba2303c0570c0d126e02b849a8523015c14841a980ae06a2202c1490809237602b87190d1e1bda2f2d38f07b65c022d8c05f1009159ebf097a88863015c46e41d3811e074ca408255004e10c4adf962729c64e442d8862b283e179411d85668bcb04fc2f297f120724d3a57bcdc317fe32f423c8cb68b63009c04784312722589cadf81d329020954277823b09de009ca718567827e22d4703856704125edc2274567aa225ada218c1d329020bec9b741d380ae023c0e98567037247fc17d8431027a406412b4567804e023c9c8813f0cde19a402b85b10ace379a2d8c08f03a6095404489290b612bce0238b1c936311e40d8931323ea4aaa267d40723b11276201931e86e34dbc57b42c1aec63e52100ce6d00ae499431f81271b6a0a849868027002e08041978b230ad20b0426789f285835f9c93282a10c7e049c6da8201065e2c8c38b9271027e112c22693610ad210f41b8930d004e0b048008fdb2d760bb46d783c91ffe576a160c057004e005c29f8a0d093a16ac1e4420180ae499431f81271b6a0a841b897e7004e005c02e820107da1c0c579867b1b8a0c2421e813710ba26c403e862d019a0b024d8c05d25ca2014b898dc68403499431f82a106e2009c1008af30cf6112c06b8fff07910806100863f2aea0dc40138fdb046a095c9488d1e840318fcaba97e70402017493281271b6a0a849868027002e1c7455e87df0a7627cc37f8805087a11344d8856b1b8f42241764dc5824e18fc1b8954903720c226dcc37d232108a611481f49693015c5a44b138dda2c4a189d67f0a560c4a316c057037218b248dc057084a246a6d0c1012151362680b903522053616024896893c3015c139827d13c1156e838820d249a156a6bec2cf2b05354e226833e9a9f015c01381370e4935360af8d4786fa0efa68fc02707912a864ee83c88ab72a84023829f054a083455080271fea156a67ec4cb23412d6e07e945e95432a84b798221042a4182550cec51dc6085cb79460b80ae13b433686670a7215743058d1885e70bcc1844169899205a4bf04a03aa4a1d8a2a2c22b0a891cae55a80a516711be61888aa08dd701e403e88d4899b139426f9100872b0834a5496c8865724f43b4883b0caa1a9430142db8caa3f4a0d3c769107627620d1c167022d065619580870e5505061c583be80af377c16d8e0500ae065426682db1c0a3234a0a405780ae384416d8e05099a1bac37c864d0cf2353c0a08c8d0506359467e8dff1bea00cc6fe86f309c2114c70483951bdd050602b8e111a9e193468f8d7d16b613a449b87630ed21e3c41d89d91bea506cbc78ddc80af0b6c70284cd034619c402b88c30281015e0d382db1c0a068c2668d1f03d2015c11841a785b638140d184cd09e2013cbf141a385b638142668195009e3234a2a8140832b133468f81e9034e06545018230832b13340d18195118604e216dc4cd034606546a382db0271351e6a38ddd1a9e506c6fa8e1109b619544ec88510eda24f4a384d479a3e353ca0a8d47055a38426a3c4cd0346065416d4d0180f201f401644cd9bc63964a3082a5099933ae2898f828c8707444d185a90c863bb2673c42528ad336e0b38f06906f25cc41b46f382061bca667c039199d33561d483c129c9333e01980411d3d33060d7948a995b13845cc4a2b82ce28aa492c4e31545156eb8685b480ef01dc1d444899d9e21746f9962b00ce0a421d3c4cb04f90566261930d0411) (ReplayFast.packedGroup 6 0x219443587490f42210c16f823d2522298c8f6836501d510e604d80f1090a11fc1c68471029a349c1bd803d0bf21b7c36c818103161b4c2498e2d19860f0c1e08a8b125632fc9a489c90d5621ac4218439101e1f5c26e85bc8873026c1528d8e876b0a9404d40f181e20f1c0a68d270932124c1e08afb150602945f040f1829a0dec19b809b076a10e4964837d07860ea400b84f508c603c49bb8467033654842f489dd077e10ec23083db085a51fc65e871f0611118636c8185092e124c62d8a9319a621249878c26887713d435c858710fe135221cc3b5029a349c24c849315f602940138a82876b009c1bd83370136125c24983b507920df41d484f517e2118c23385e907b61b1472f85910c7a1c7c2ae43b586f60cdc36f849909262f846008bd914b20df41d485712e4d053604d87dd07860f0400b814d09ea0e3c1d083b502a603c21dac09b029a1b142b887dd078217e436f86d9092a1b4c2498cdd19c21aa4435884327962fe20a6c49509260534243848d196d05363ee83c3002e0f041bd833701361b7c24a818103161b4c249953107520edc1d9837d08fa0dfc66e8a9526922e340a68439056613bc611879a829b12543ee849306fa0f0466e847d07660edc1da9531013617e436f86dd0da610f44d3814d0876197466f443b8c7a19bc223846108751fbe1ab8e908fbb12542498499119e329a32ec52b2ada197217cc2f90fc111f624a8497092632941be8cca86f7349c6f2837b01360e6c1c5839d100e11f4a5e87dd092a124c7378d632f0639a23eed7850fba1fc46a88d212efe39ea23ec09b08fa358c6788d731c2a0d9c6a2889b1ad511f604d839b0fde33a4404847d1016013c24e8e6b1a423a12405cd971a42363a404ce8f1a4239ca23ec495092638546958e6f0ed6059c406847c900f3a346b88d211ce11fbe1b38cf1071633a21bdcde5071637946938df11aa2026c24c839b100e0ff46908e7b2efe1fbc3ed94a706f63a3c6ea85d10389201e1cd9411073a382c70a8d451a42365a3c9c4ef0baa126c37b854889b313648c5455f892a124c02084e310110dce3e587db2f11068e2af849a8137026c0d1879306e60e6c69d437381361e4c1b98d3f0346384c403838b1a651e4e1cf81a28bfb5e2472341a3834620fc3c980371a1e009c1b98e13092a124c68b898906c60d643e387eb0bfa5e341c88d3d237239cc41a8e8f1cfe1f143e0837b111a1db44058dd71b8211f40b096271b3a084449b4989907e1e4c01b8e1309ce26222fec3731c2639842fe8e649a2f0dcc7098e0d1add20fe0d1809b06e620fc70947938346026c1b98e130f2620fe6988e551ca2201c1c88e468f27345c0d187931ade0dcc0d18e8f0082203c6e747939a2e009c1b98e131aa201042fe8d13008a1e4c748883f1d160d5473282b912d2367410682b4907f0dcc70980410bfa009c3c98e9112ca37040228e191cca3844393883e9c33009c00b81a3092a124cabb947900be103c73a8cb68f27011470980410bfa005c1b9836106ae3a2c732805f026a04dc3c98b5b005938362fe8d729a2f068c04d8d0f0082345a6e7c3911cdd17f627385fc9a7b384c27383390f82202c407978b1cf639bc7308e091d09343e70984e701360dcc69f8d3b0bfb17f4bc5483586e63a2c6b58e6b0082203ea7f97888347026c1d18d268137384c70684e1013600f494483390fae1f04405978b034639a41c68e7a8347026c7098e0d09c21f5c40781a3071a358a0d1c03d09c20ce43e0880b2f161f143b687bd0e4e1f5c73791c10345203e7098e0d013600f427083390f82202cbc587c50eda1ef439387d7296e20d473781a38346203a41ace131c1a026c27087d7071a37c2407cd971d0a0d84746880f06c6343a407c2b9004e36a47308e111b75068e704838d1cc2365c1ac8e111a1e328c6dd409b9c1a384c70f809b07160e6c737978b101e1d540d18e1f01360e2c6b1409b9c3e384c7068e471a7a387c7238e0d1c26386472886a52f16202c41a94391b9e026c1be8e2d8932124c65283db193d026e04d856d06e6125424b849324ee32dc6658ce124964db270cce1f1c3134f672494c11a79387e7098e0d1bca1264a5387dd10165e2c3f8978d1c3e0e6c73d8e151aca365a70fc39b0932529c3ee880b2f1620ec2708e851c2a365c14f8e1f1c6e195c9f84e158932385270cc38d1c8d3856a5394ab0fc1384624c84972b5d0c6632a83189a43021c24c84952efa3482706c3731c15382621283b3194934f61c68e509a5709848e94373873a0dcc6f2447b9ca60d7c682437386e6384c27387d7074a349a1b9c373071e358a1b9c39d071e0e94709849509260dcc7048e13074a0e3c1ce847b09b60dcc3eb8e0c9a431254249978086e7126424a8d311a6646e43de878f0f8e0dec1ba83731a42020c2a7825705ae0b84ab18d2a88f738446988d331a7a13b42e883a1237234ec3de87c10f8e202c1bd847b1a421a7ca874e11892a124c7088e099c8e0e848dc8e6f1c121f02708ce0d09ce1f5a706c49509260e84bc297971ca138260b3979499d312542498d092f32343a3ebd7850fae552a110cce919ea08846cd4ce9843a086c688447b892a124c23d409987b6220204ac0950131228e7858ea723ca33a40a780730186228c5d988bf17b1381632a93392a11309601f95189847)) (q (ReplayFast.packedGroup 6 0x1186000919888730004b0543eb80024f9a0c6c00103190f560008732876b000441343838d7a1acc148437b9bea27244808fe086eb0be41b982b51f86433486284e52bb90dce80a890b200d0be617c8d79200d0be6021803f1f8508de0dc81792a62066c611882884531c5c3e7413baa6206e409d81790336308a110c9fb233d084642b86fe8347293c52c8a4d14ae479c9ce418b875248bc8444185845245ca0c0c41d02e70f7c32a8e232cf103d61c182b28137009c52c408d9dde060ca4c400582160c22001c08d2192001404681730aa61444aca857101ea20c441c87c70eda000c04d8f4a8007401c27285110302431422994f72ef60eac00195652ee6050c0ee4181911a51e482b81811dad03d62db80f50137026c4e94173857223b4279896c81eb15c47a59417200d023627883c124625ed4008808c81e313bc3c384d4813705bc0b94005800a026c1cf90c2813715c41e097b52462004400283a909e202362249186800b0e2cabb97f5043100060d18dfb08c200041ba809b09de14443388543030a00041e3801706ea144404d84ef01e2126424a849307220f044c28ca68003000407880050316000400280f51cc500161088005011a088411b8e3b1cfa266c6b8423781ea0012110c005011a0ed41104211800a02341da821104430d946cd421183460ed4046806d04223724446891e84230014046821106ca38ea108c005011a068c04d821107aa087e1fc8ce68423001404681a3021e1e443b483650f3a3a24710888d030a27446df4005811a01b41da809b092e0dcc0028e531b0e389c10f82111c920fe42128ce7111a0fbc11b8dab270e385c1558b5084230dcc0028e53011a0ed46c3821f09be36f41bd418588c2026c2f483f9084a339c70483eb003a04349548e0706a1001600280f081eb0d94046c08d03460004078809b092a03d471a8d031c560e4471781371aae0e940a68e3d1c6253f4bbf40f5811a0ed407a8cf504420ad207ac08d08720ed40d180f51b2a087417c81a301e20e447359789042103d621c808d076a000407a8d5f08720ed4000808d01ea362c49e876b0f860234157843881eb03c407a808b002e011404d805f07225c34016820d026e0e9407e814d030a010423d8d8f101e36720c2c0f101ea005c0228d45030a359a23dc4dd27fd10e604683b5034600040788e891cc634446cd805f01ea0114275970d002e022c1068d712f3a00b2046c3b501360dcc21c93f91b0e02343f08d5b1c4e1db449e8e5288730dcc078809b13ae34121eac3651d110f4e6688b4e86e7068c078839f1c99068e0d1837319fd068e078839107a603c46a881a300820d84738880f074a3a421e9c37501e201140d182b912d2083415a8d7e86eb00046f5437386c6068e23e8de483170e7c7214185800203c424c8495092e0e44a4f87bd0f8e1fac1ea800b01fa0dd4016805f1cb900060c581850002068c1ab8e8884230e9474541a386aa062e0c2800108fa394c1ad8e4c830b000423e80f1030a393404687d90f9238446d5835d12ca34120c2c0f10722062c00081850f961f6c1aa8e8b2f1239aa0c2c52100020d6470883550309067e4ea84ef2eaa068c26a4181806a08440ee4001813600041fc818108621a7c0c580f1092a124c1d183730b223a3ca9e8dc11c22067c3e6437381e20e8c1b98359013600041fc818108621a7c28284e307a610e470887cb0fb65e24737855f1ac510e66dd855f1a910f4e04d867109de54f42898d090a8616dc8c4437381360604338818b09de11f472a808d0fc21f643b687c91c2236aca9e9255045634141068d87006a5aa20c0c0f103020e9423e83d2830303c423d80f50a0a11f40c08e531c8e0dcc7088dab1c4e36a46c38d5b127a1d8c3e3808c830303c423d80f50a0a0d5c2718e712f121f843ec876d0f9206047088dbf00ba36a440284391b3511ee23d835706b2344223dc47d08f5164623e8591031639522c8c3590316344a1e9c7ef1ca9000623e800101e2026c724835706b239f4685818b2a7a39fc6d98e110f961f6cbc483d28a0b0e4407843d3872239a2046c0f1074a0e442fe8e548117022c0468886868f25742ad400181e20e7c0004005809a127404d4001800a356c1e980051c9a040cbbf87f50fda1d543e48e111b56126424b85911ca6141400083468b23026c27786712a7a062c92a8d051caa389c1158d8709ca3102230c3a301e10f4e00283d30fda1f24230447d873e03c2230c0f1073e38446d580f106ba0d6c68289651ca50f4e002977f06f703c41cf8d5a800b0d5400287bd0e4e1fac1ac8e1106ae5dfc2304005892a125c1bd83d507a60014257833886f71fb43e483591c220dec1ab8461830a06061ab8e11013611840c08d7088c30d64678437b8fda1f2470883590fea1db419b809b06ae06141bd8d1119f213bc338818b0a2649546898543041a23b4271954d19e90dee02083570fda1f2470887f50eda03c407a837b1b7e36a402e8d9b100a13ac21cc20d2a990dee70880f112ca062c4338dc083170e94078418581e234346db89651d110606a9e8d48829b1094a6183bb123503c624a849301e2053458a8499194e349c1e18a95014a2fe2078c37b013617e436c8499030a06040c586d3092603c4238838d08fe121421c92ff193e330c62983c307822a2c65f86ab10da) (q (ReplayFast.packedGroup 6 0x1d9c41d8833097a463218bc00311da401c06e8ed7006a139408d90c90ba214dc10683c7002e16dc7a589b903ba17542e6854f0ece03c418b43458ed212cc39643179066263c867411b800623b406e85d1041a16dc08d83f508020c5c1a2869907460e347868f4b03ba1d9c4198375219a472c8a0886922890dd67f091cb1fb90d1618b800311da1744106834513920e8c7a24345862e046c200800311da174410680430d32509c4b18937074645ba18bc00311da046c20083f5200e3eb480b946720190bae01a96aa839337b4548900682370f0408d8541089e04a406e9239105212441e380170a6e14f450485d50b9a0e343c0829082371504227800311da037429e85d1041a0f1c00b85b70d3e1c644fc82192ee617341d18b0b1f26153c1b9854d056a3d2a006c2a705f6212a001c00d066e037429e85410a6e08341e380170b6e046c1cd85d50b9a0e7c1c5800303b207241758ebf1d4a244477f42eb8ba22aec10685b721c2154c4dc901083935044115840303923f348708f6920be43ac87f90d50066101a0e4ceb31d4a3bfc7848f011d920eb477d411b8736174487e800d873e072400685d1078e005c23885f923e610f429e85370baa17340ec811b08e24f8411b8f6521de059c3528b1f2ce22bd208dc11b039200341e380170a6e14f423885d50b9a07642e881030bba00cc08c921d109e46341ba41d987ee4c2c175400d88e214f429b83c7002e11941cf85d1078e005c23881c90bf247cc19b853d0a8214dc1c583c1130a3f247e88f111f8e177400186a509c2154c229800d1f8a0d1465441c9887a15042e883c7002e07247e9840313ae2b242e68f450baa10c418b844f060619243c441c9823614f42e881c92812461c008801503b20e0c1cb8f6d159208347b289511e3d0e5ea0483830b9a17441ba81670a820f1c00b85d508620c5c22783070606164432491b686eb11c41c5899083b32b24238853d0a82174429b820d078e005c2db916f202e17542e683c105d6113c918812901de153c4dc85fc8393046c20183f7071607641cf9017045600cc7b790f121ce41940b3832d0206021c0e4805528d507660eb83f70806046c06e85d1041a16dc1cf841922de0dd48d18f98823703740ec839702363ab21cbc0dd1dcd046e2e880dd02360e5c29e979307ee3b9435284e11dba3b6c2ee878c823703742e88ee503b2037474d811b0d76359476e46bb8b6e03740ec8e9b0ba208347988ee7131e1aec41c97a11d551aee2db80dd1d36059c2e88f31106e263a08dcead020600e40b3811b243a213c77386a51bcd076606e85d1041a16dc20189d728aa0e0c564802f1e62076435d8e951d463a5c08184e503ba483c6d28ded0ec612cc23b97ea8d773ab40b38edd020652c475c41d988e2336c75b8ea91d8225cc0ec46a9a3b6267a232c3f7230e00542ea85cd05d72edc65a887905d6109c23243838a7a0fdc8c380150a820f1c00b8a23146e507c21383828bfb3f4487780330bf90dd67978f191f523c341ba8f9c8bfb3f448828375202910660b38d772bba43c21bac9370ed648743b187eb1b4e46b423b91b484f30be40ef91a9056a3f0c7a58db1022e05842af417fa15e0ad480240e5821e0a9a06ec421045a08bc036853d0a82174429b820d078e005c58685d50b9a01f403c93e1026a037404f808b07220e8c1e0802d017647cc50f957302c2308c05e82a7078e005c2db86f1021e1354207854f0b7e2b3447e83751a523d5c38392f501c9037606e85370ba214f42ea85cd00fa01e4210822f054e08b43788279078e005c9f0854102fe2d5c246844e84f304d409b807900fa0f1c00b91db037e04ac14686ed10ba00b404a8d5882ff0f1c00b85370a7a13542a084191b5a21f418440dd8782108411782a70a6e174429e85d50b9a01f403c822d1ef61bc40bf88870d76008c58686a908924f842a083c701ba09e490985fc8d770f1c00b86f109aa00b44258b132c951aa611785d122de3d2c7a2904128be03f4425465d878222ca2fec421045e10f42a0959d037e095c657844924ad179e0e3890c8b7b0ad42f144218b7a189c27783c70b7a0fe421085e70a6e0fe420083c7002e01f403c8137026a4f8411b89f50352185415082f31346044493f888b13fe273a2f3c017008a022cac980f30c0e00b4150898088434fe41e386712eda08d415288c10bce3c9c0e3841d271610822f3c3c7118213bc338953d0f2a23bc15293e10b4a08d478585d121124e2c3c945bd8ce216f44ce85668b7b10c436385e70bfa0a842de45fd8a6e0f1c00b867109de1c6443e83170bd2605c9a745bd845e54f433893e100f201f422781291ef617449fc83c70dca1bd42138dc70cba17f42de90bc8bfb0f042fe465d8116482a2fec5d10752240c90945e78a82179a2f1d09f218a415c2f190c08b7b0f1c00b89ed0b231c642e886c7078e005c33884ef062e32142de82a1159219c422784270b220e4471245918d3e2b2410685b70b2116f634f8ac9041a16dc5338591838e164490788e88b230c1c0d2450d8ce21434be597f10d75157e04793908a9b4edc6f48d988a3713bc37b8546840f12ac1034505984648e224cc2bd0a36082400e884a86970ee41a540ed84ce03b44d94497a3fe04f224ac1031849000600086f889270004940447d800248ca23dc0010a99) (ReplayFast.packedGroup 6 0x4cca029ccbb0af900d61ea8671058a13c415381d5006a0b9414a857d004e2a8201ac6710ce60b141c5839d07360e7c27880d30afa009c7fb8d53041a0a9c0ea864d1e1a08c4a46908902f60fdc1e48d9113ba35dc01a85d927ee3f4c7078f6f2116014c878417ba91a461c00882012c724a443698bde81a719c415388bd0dde1a0414081d50ce60b1421e839d073e13c429081d91412144c29c83c501a632ec8448b3916562cf459387050b36171441e87a11bc60b740d2817b037a0eb20ecc39f1e1a17cc37781d50ce619c4335864d058a0e2c1ce839b09e24854067869d0a8e0764844854f041a3e2c6c88d7703c200d43b587691bea1e742818fd30d9f1a947e64503afda0584184831b05a90b161c5839d07360e7c27885b70d9e2c342e685d50f9a1bb416289f113ee19c450481d90a063c346c882a70be6033c4f990890a9e369481847cfaa6248e2281c2c507ab1134a08433d818a0f52162c4f10006485c00197e12eda13c492a85cd0baa1f341628cbb05d20b02162c39f0736000c1ce8b0d1e1a13c41eb850324aa16dc1c59089058a51548c383f711d6422481891d12cd23692162c4f100064954bf089a10b9a17543e686ed078e10f419e844f27c204a416288a28f9b15f437b83d689031c5c24047cba88624da39ec2612015155641484688877118c35c87870875152697f842d23c1150e51d8a690e790f5e2a480030a850cb635280331959058e3b7878f28ea4e32029c103065a1554272808504b600ec0f0886325a236941eb87630ed6030c38291932f8a1cfc8a3940b0d0a059c0b281630d5621b43a4818d00a603aa3e4c2d705f241047a58f4522de2e2419c42bd8baa0af2177d0172922433a15ec003057a13cc36c925519f90af615e82a700061b642d484ef24aa0e9a15ec2bd027e224467e42bd8b52000c36c813f0026049cbb6813d0326211494982bd05220bbc12b46d98f9214d436c863f157a350492146d98f92000c2d483c7002e1b6444883a68f931c7493a8585078e005c489479b836a2d523cac2a7114a09f482096b50592293c5ed969317491e4e01388d90f221e34094813d03561fcc380888f11420c5c15c84cb1a6e224415388a504fa41045948bbd14965a4c5d04791889a112c91b478d947a48da3c0c97f12ed1cf65228a7f059229ba399c0271465088611090bf07360e7c1c58f5d21663f04a5e90b90e5b23c485a4221873617e41cf839d1f8208840e38f5d217242f414f80390d4a059c27089a5213908861c5839f073a42fc7e082211f0a449401c839b1f1644d40b394290e7a1cfc41d876b103a40946468d65226e44c4a12829f221508861cd90bf09c20e7c7e08f5d217242cc01c81670d4a0882393c05b0ab51be60138017096e130455746df9326000c3ca46dd80061e4a36cc71d0a7614d45a49261162615ac08d46d3a7820f22363cf7b03fa2b1a35dd1050caa4402311c3c7002e185431489a28a130f0428446018e2a326a17bc147047e0bda2fec0030b1a33ec31186108b234c2490d458393ee15f22bcc4412e9115362bb931c8a83063cb77453d804e005c9018511140914de2c7858715f912f627086a50a6620bc416883b106618042bc4465807a10d6b45876a8863158cc3482568833060c0754407962e0f221eec3591f890c16ae28304875b54bc1cbcbd9125e2eaa1c1c8f32bb10dee1cb837b07050e5e1bd83a518c90dee1cf80030b9a0e5c1bd91a10336064c411821886f70e9429a800312ba2d24376837b040230aa1cbc39f078e000c1009197118208621c3c3a518ca0e0e1e38017074a27c438e8dd30bad0186030925886f71c741e380170b5249d48cd86a11dd10dce38680e8862f0114b86427987ba3daa08dcda304ad04162c186ca81bb01641df40038006083408280dd11da046a127cc8d027d046e86382b5201d041608280dd961a0372082c8ed27c214f429b80030ba20f1c00b85b7041a041409480dd00f201f409e818f037209e408d80fd00460f041a78435140a0f9c2a7824f0d3e0be41b9837b056a03cc7a5424f89222bdc566411b878e005c016811b002e4e0450293af0dca1bb437a838710f215bc4ad824f061109e61e38017240609e4016838707820d3c9c08d2d0abe093c558830884f3352c08dc3c12ac90416001813f000623b42a08263020a08342e885370a7a23b42a0942d02360c5c13c8375856a433218bc61504c509e627283c7002e16dc26a854f04f237a208dd06b200d0376001813e806b43bc6de8fd08007037401a800311da14f42a085d10a6e0f1c00b85b70baa173407882f90a9e046c80a8fad09c60ce448587c50d3e1d547a894532019046e10682b50069037608d800311da08345668035041a0ad406e428ba20a097484540dd8ba200d400188ed01ba16dc75c9015202e00dc8fc84b3003d00d600185d1006a43320e4caff0faa113a01ac11b000623b406e853d0a8214dc10685b72192401c76b84e5006a0c5c1ba828b137207742aa81c920f50a2e10685d1000623b408d90c9200e037476b8035062e0dd4272853d0a8214dc6d881df03930f1c7e1900709ca432400b85b70ec61d9c3c787eb10660a2c2bc869f1ea20a84862909f221a525423b81c885173f0c259854f09aa4dbc2f585e905ae427c886828a86eb401c27285b7219e1a947e189370ed2)))) (q (q (ReplayFast.packedGroup 6 0x9140ac82f122e607447d0844f057e109c15385d30b9644ea15fc2f912820a6c7e090bf217642d416e853105c507b61228159004e005c178917303a210f422689ab03da248438e849f20e21eb20f6c44d048a056401382f122e601b421e83c9057e12dc91f907126ca07b215fc24503a226ac6308027002e203401383c9089a09140ac82f122e601b421e97132a1e48fc948907103d909160e88027002e13b48c0866b0ce6157412282ba82b308041618201004e08d400b813505e205643ef858d0b0a162c510913f0e960f041d085d31e06072428f88b3110e25c47204159826a0afc013834d00ba005c679858f02b240f44ef434d804e005c67991da857f009c09a81d1069a476c15f8f7b30521bb437a85bf073a0e843ac838f081e066c23694c4869b5c4c0138235026e4b94b8983c90b664a4406d95210ac622548b5875885e345cc0e893e12482009c35f86e52e262c8411a83c905e2476c972843125210bc601388d92add085e7e082f1043a085c7d542f19f6a083c7dc42bb963a17244f4866b13bd09161d281690c7107460e884f527f210f4013862f046a091402f80590576174c2e588532342156c92083a1071e0e942c680c711264e7c3bd8f5105e10aee27a8027002e0f24122805f00b21d644ee86e7071e464431781d100da10f4920855b0c2a07b65a18b6516fa07b451f4245848a174c35c8b21048a174c1c783a109ea19bc35c8f5103a2020402388050c5e4fe472f84492e2650b42ad8d911f160a842de42458c5e13d412282bb0cd21c0c65e42bb8d8a0d34122813503a213d4a878b21197a51fcb898e9908920aec325434d9a3e09161c783a10102011c4028027002e08d431781d109ea4fe421e858d0b0a172c42983c10ab6490491084d5040e3d4472f824505e21fdc2da952116da2d6467682fb0e5d0bc68de88771555081e3bd844b0699074627a843d00ba54f401385eb0dba224c1d286c511b208d40e8844d0cde19a442f8791197a0e841c793e11f1636443d682ed043a4e2c1ef41d1804e1b1402e84f50c5611240e885d32a1e5c4c1e4838f10924b920e8c4f500ba009c3628f510d8608d41d288930bd654f49fc81d10dda5a841e0838f24823e2c6c882072a422fbc1788886840f0a8497d8f0b07be2aac10e82b483a3074427a84ab040e15844f18721018e0f2215dc2a1057517ae0e884c30bd60822361c4f508021b0c31545eb899217ac6ba462b82b218aa3add6791eb91cd62178c1b2e8107ae5cb8b3b03d61d6c62e8b9f156e1cd45cd83c7148a11563d193130306115440a47358eb62e7c0f58ab70e6a2cea3adcb8106062dac3ad877903d64ac4b3884710f561a3c3c6837d0f26119a3c6c0df07911de61e38a4503d62adc59d80a507822dd494d87470f6a4e741818b6a83d707ac5cd83c7148a0c045b581b7060e2e7c99787b72ce21d2421e813f07821de20f5c30116d606dc59d8307173e15dc3c693572ce207ac9e6847116ea2e045c8837d08d21e4e1ed963c8f1b054c9e68b908ef301b490d8b748eb7009c5224735836211e42bb8df90dae4a0a37fc1c12c2d1b7607696d08d3702cc135469196023e2231ec5cd0db9139e0018d22877b3e9412d90988573000c11d4289804e05a414483c90cda19cc38b86e71186193426582b9081a4e14bd583bf071a0df41d78af709cd0ae601382890ce615042658169079219b438f87170dce1c041a988d911861e3444796ad134e017c28888a1057206ac12183bc85df0bbc72d863d202a5244866463d88be524440e90c314063d7a22fcf1f2016401c4e28326877b230c3c6888f07660ea423882b90996009cbf388a514920b5c3bc87950f250a260b48353004e236446183bd0512188420687350f190a2601383bd02d208d4144861f0a3658943ad964d2fce132c3ac8e6d054a09f422f89ee8513009c1de8d37126a1bfc448801702d23f6c14484f309da0d4c46c84cb054e55bc42582e104fa27ba1dec16906a6009c3388135079218f42d997d12de20ef479588868c7b009c46c816906a61e442268671118619342be863d0d360bec3488af70922139e87f8fcd21d643247c984e705c518f6013867111b218f2413c84b183905a601380170e3a14d4001853b11b205a4338866b0b9a34bc31ecc1d0402212a0b4cd61004e000c10088910996174411a88d911861c7400b8e6d0db2463c0b48827211218f442582a70c42105231ec5d10006005c350863d0cce28f44f7482797ce54fa407c37f077d203638b80a705211fb600b87ed0791202e78a8f2300723ec217bd1f70f420bda306c60d13ba126a303c5a90b4e575a079c01b002203cc01395930c0d107620e82a51af61074405839d053e09da405c3a11af520265ed83c7149d1c2e387870b17b5201e562852b1631069e0d389368c5f108431747d787f21f5a004c78f0ede0aac10b8af9001201fa3fac4ef07ad037602f80dc8fe3011c09f47ef87920e041df47ed94da05023eece810d0e57ba3edc23b0fb3000c33884ef2e6d1f5e33886df0ace5b4c46e854a8fab19c436f85110a1e4d3a3e6c5112b291b4e279869d8a220f5a2f9c0d72bbe45aa2eccd1d2129140e2cd8ba487ab2fb432f8aee875b144c1eb42dda00a42d4a0090be83b336e41e441d580862dda0dec041007e3aea0bdc4c109720f5a069c1290892) (ReplayFast.packedGroup 6 0x46422cfd705256d15e663e9837014a1fa41c145058a0a3d5c298cc7d004e25e41f44505a42602d42bb8c7d004e0fa414d859918d2036c7ab930115d214140948c750af2206442188888a3f005c09a813700fa01e442e88d5139e221a263cbb5098e2f8a24bd7d3292e4f6c7ef447d9bee1fd2211c8f121d90fc69fc87da87871a4c34b8ba8861b0c3488243b5828e1a1423e430d8dc209847ac42b1a9ea0ac4882910329ea194c87c802719460f241d594f50ab642fc18d8361219e0e2c1cf90e71ede529c3f0879f05a90ac6651843d29ea44140368027026a04dc73692410e021b9438d91db1c1e440c85f906507924d94147830d2ffe034c2dc81bb0a562eb46058a5d177e030cba482b11a6a206c35183b4861b022c180979a851f0bd442e426983521ba41f8422394922d3a0bcc95729ed0546a43941c81eb24b44ee40d397d603d40e080d3180e1134100871f05ea04fc6ed89390c420c5441340d381ea30041818c0901a62fcc220830102a2069207acc0117b603d40bbc47126ad03d66008bdb273a1edc40d802714b6034c5f980f5180e113409f90271bb624e4265814180a25eac0a040f588825762069cbeb01ea034c60040f5889204a407a91c917b503d60d28c0126ae05dc48b847517f60cec07a95e282ef30040bb8bea81a70c1c06941778892034cc05862701a730240bb847108f211cc0d28beb01a62fea0bbcbeb02ee4d5c5ed4177825211248e44151929a25242cf8bca81c31c5c30d87f281bf13e465e40cb89826002050c3db2709003e007847f1661003e59b84712d660c0c59a81a5167a124448780cb16661a0c59b8707029206c4238843f094e117440b8813103e0dbc3fc88010f72593c99383cf165a038413480a301422cdc25388190e8e10fc1b788170ff20384075807104d2037c00783ab0a3d003e47a88f9001e1f84597819506ee0f042ab8987167103860c380c3018a2c9c59791910682108c31a8631165208040f540cb966e11c41d1838d019606c438384a710321d1c48780eb00da207c3dc9327165a070466c40cb83621c1c253881f0f724c9c59680e1165e03140658a3904462c9a070c1b10e0e129c40988012c9e0f2c1e183c114722ce40618b2723220d049c281eb088a60940708bc6824711e42cf80a5255502ce3588490812f009c00b8097061a0114059812318f20fe434d4123816605e45b3830d004e005c04b804500f20a840918abe816705e45b38027012e0544649830d060e325424b82fb02ee0a9c03c8045002e02cc016828f18f20e7c23d449797b2012ca7a8c910aee14ac1d29100861b22d4186447b85423452186c17916ce025c013801723fe1412132c0270372005c24b4179841a054404b817919da05cc1974179812e009c53d80731daa08340b94151812e0dec0138a7b19220bec626815119121a241868097013e06e4c19830719022f641008c950aee23fc61a870504ca304c31b823d08f616649488c6c82a30bec626830d012e009c0dc801702a660cc1838c81192a1a145ec8201186a18dc1bd8c910aee1c1423d929f0b32304c63680db23fe06a204bcc79091a025c0dc8179075e08dc0a88829089a100c3178b6702b20a94649853107522f64917896e812f12340dc809726b2049caa9832f060e325434380272bd24e0c11b83f316ce0564207874b249a230c7cb8d890d4a074204bcbd9037216f4153848d02f254c41d782371052025caa4815919da35ea2dec5bd091a08da2dec1b90d0e493424681792bd24e0c207882907e6011c25d81e68b774644b0683be8ac3156c32981ea81a7054c069427f817a060c8f5827e8a8b14b4508453d8512152a1dec8e3077a09741308f528a3f4f841e442c998f230ec164823716f912f6925867e8547040415581628097147c02583c70a8a0a8c2c089bf074a14f4b4f97bf1ad90a8e0b0804b078e005c1d283c101660e8c908829f054a328c2db83c70096147c1cf83910546005c2c480f3005a03f425e8a910ac2432a25ec55b1f9e3f347e98fd11ba2360425e42a3a15e42cc85e8fc12172010479c8553152247e408090bf054642722d3d0cb1f8615868679057055a427a2aec8872cf915162e58545016616a42d383c7002e47fc08588b3116915162d4960d0a3e5a7c02583c72b2614f49f08d6c8a7b147cb1b8cfa8a3f000c6a1451587924d948f144d19e960e8c864428b8516405a1bcc1b506f1127e224853c89331b9424c4493915e2aca084c1090e6912067fc880a88db1864240443188061f521a5c51506950bae02182ea87c3113409f419989e615120c7c5cd1fed04c60c78198812f066c04b4029805204c21efc4d107c10d361e38606862f075c84442f1804e005a171c2f90ee10b761fb860885870cdc3df42bf91ee2382122c5bb092507b60da911483a3373445d41818e2e17b20b9c0271181025e0c7809682b30e7415f81ed048a0564013823505e245cc0e8843d02e60c5c8bd907103d60f249b2939f0302228a0b9c2bf03da09140ac8027046a0bc48b981d1087a0f241d2838f15524644838939f114607ac0b9817e857f0e7415f844903da09140ac8027046a0bc421e82c30b6a0c5c06b939f083a228a161c2bf089207b41228159004e2364178917303a23c2c2a182a71182174c2e5884b0de200341728dc5063a02946cf42bf83da)) (q (ReplayFast.packedGroup 6 0x1140af8d4e820b05141628121078e005c00185cd011a0c1c2e887190b6e144c92a86df09e6046c4ae83a3240a538c4e993b71b3204149708929169636bca48802f23a241ea08dc3c12ee61c642e881450a261b7c3a082c5024205ec00182fd02960dc408d848b031b1e9c227414b8ba2051428986df05fa0f04090800324aa13cc162817b078e173438c9089054e1d041408499060e069418186c1034625ac1d496df00e60e24a4880951dad05160a2839f029608641e383070006055e11a9390829705141cf82bd0006257437e8ea0828b000c15e81450a264b9409f4145824205146b085d1057a05ec00183c7043208d412a908902961c640ab95791d0205de9e98ebc82af1a3c35b841119aa42247408ebc82971acc31e4145961a04fa090c5d10b9a0f1c00b871900060dec42b82110b061b64144849b0d96465c1cd8218811b130c26484bb131a5f82031c063060e052a031ce6d18f22a2c0468c531986235c3d787a10f6e1d243d987970d0a052c062871303660c2c0dc8157306630ec65892f9024218dc64f83eb0b26166c53180db028a0b7c0c6823d04fe212403181e919c6101c1c882c8828b06e434281b3030605149a181a9013e54c4238854d17d1055e9328127050248e49a8806d0831052e736808d061239b463c80c5011a314c5458b03028e1c4c00b861b17d224aca4c93e508e2327c0a597470ae220343bf85b314c5052e0628681274e4e8c9be8a62811b2a2c7368c7917d2031438982fb1606023497c8471193e4b2417e8af6829334dc33c8935101a492a070c1490186105a062c0c502ae331a062c0e1198a052c04c80c5160a009c546830318f61c3c1678cc10f6e1d242dc80d3014a52647ae847108090386070817718f5038665f80c5160a03844648cc681c332fc0708cb3087e59c20a5ccbf02ee31ec38a8027151a5c8c3db881b02ae331c0a580e10b9232ca0bbc1570b79052e0a58157818a2c140698027151a05dc65f414b998a03145828027151a034c052894b198e0c0c63d870f2e461edc40d8749197e052c94d8cb919421a3c2e7847125aa4ddc0ab8d011051173e65f8027151a031458281ad094d172621f91de829732fc40d80c502962c12062c027151a0c0463d81b3060e331c3848cbf018a11c4253881f0f724cba062c0c5060231ea062ccbf0e2a009c54683070b92173c65c8ca12bd2031404f92f48b9f0c1c65f8715004e2a344a585c9197257a404f91ff02164bdc06d8a628b93331c0138a8d036a4d2c40f87b9064116f61818cc6880b32fc013809f160a2a34202929b1972328434792d526ee4e4441445b9828e0bf462a4579851201144b480f48a631b3436b85c48a0b07e49b2415b96da056c91644eb9452290423c8a46890b5adc0ac967c88db13c434e44558d1a1a2c50689aa81e303c433687f4883f341c1844383874a0e8414d81f3027e14f4013867b245640b400b880d2e26543c2a083af05e50c8e2ad81ea85370c0c1c1802727c2070419186e72d5a0a6ca16922317fd0fa64ee875887074f84b89433d89d609848e08c250ed6002c39f9334866b1d5408b430f826e222c680418780061b141789713030d0a6e2658758830f5134307819e82c70aac0b18798824703f46f640f587220efa04ccb7f172a02640f5844505362e5407a8b9d030e258440a8757004e290c0da8919122a048c17a8b6085372e5404c81eb088a061c07a8b9d16d22e5423c9246830f02640f580f5173a2e540138a43030e2da446b87b71036111495a418786022ad204cc027030e0f240138a43172a03d45ce80d302ee2ad424680f5173a009c5218b95036a0a6c075874710324d2c9378b8f087e2e1c1be809885371b54036844d0b9d061e07a80d3004e290c5ca8b9d02ee2ad42468187018603145a38b730b660a6c2398b8f25920df491481d916c22204340834107960f6c5c39361087e107c3ff827e8537009c52180f501a62e545ce8177156a4d5cba88b6882ef11e422a40f5972a009c52186d502ee1c5c1818b69060e2ad43958405273a2e3c3db868f08da1d2495d880d253603d45b9417783d62e542228b95060659c45b4414b835e11d4a3b40ff951e29d41678a3e816b3d5c01383e90536484c05a806d01fe052c38a92df236e05dc11b414b804e0fa405a806d2426121461e8c7d306e1c343af87fc81ff009c1f480b500da484c2428c3d013e012c19a8c7d306e0e0a05ac29b2426121461e82b9016a30cc1878c7d0e1a484c2428c3d004e0fa40da829b009603fc05291b7247208dc17d813f023e11c42438c49087a0f042528c7718d2204c0a5833c81ff484c2428c3d009602d463e829b00060a94b3c40b5816a03fc19a40b5a426009c1f481b50a0a02d499787b710360a6c04f80a5236e08dc09f8471087a498a07fd213004e0fa40da8505016a4cbc3db881b090a30f414d804b027e10f44b080ff236e11c411b45058e2a009c1f481b5060e45dc8db87b7103604fc21e8de0866b484c38a802707d2141403692df01ce46dc3a381b91032257c21e96ad066914162428c3d05720a6a242c02707d212147ab8505236e14c421e8ad504c514c624296711ead141638992df10e259c2242cf57090a298c2cd8530890b009c1f48f57036a141463e92132cfe16646348307236e15e4227859f090a1a3c1be8467084a) (q (ReplayFast.packedGroup 6 0x11a684487c904ad09b6234816902f60f1c001823529ea0084844938b04ae18f4ace405f80be09b4234c00302e509b602f8045078e564c234804b0956221c045826d0cb912ae02f8045078e005c34d855f0042012c420426d804209b44208a19046511a60b9805f8956017c217c2210b69017e010846900be10ba13dd81d07826064a5d405fa7c2008413d90b7026a04dc44581c7026a017cc0b83c7002e0084023802d19f60f0414f89f52dda530a13dc22104f512ae0108469a9ea071a217c0211af50fb601083ed12dd10b61e38017004237621f6c0211e9e0d5c47242bd857a0fb2091c1610245107e5ec8a5911a62f8220ecb3f16810fbe38e867c86e310f4a5d898a85e72cb4ac18b36857f011cb8641af835e45da0ccc17b033213cc910426d80064d8c93a41c9800649d20c2cd4d110d05062d997d0818f2fb49884021878200841ce81410ba259f2010c021030a07241ce83a5078e17440ac823307420e3c10681410b0a031c0fc82f3155621546cf96fb21861f4c1369006839317440ac8233078e0e841d2839d0282161406381f905e6241c15f40c78ba6172c2e88141078e005c2c580c710a6271c0e442bf874205641d2839d06e20afa1dec2b51b250dc610685d1028208dc0d2837113920d5c79281671f650dc60d289c9159d0afe2e881412df506161d0839d0ba20504b7d83c70042061417983a1074a05641ce85d102820afc20e8fc10df6059c11b81a4857f0e742e8814106e20afc6cf82a5053e41221b8cca3054a0a7c2d342f38a3e056215fc1410ba20e7442a84dd1b3e059caa583350f89081e463915506ca6112010c39d0041080e0b388c5126d07d635784aa804300840a0c3c12ee605040fa41a7800608e20a0c58d0782559410181a72ee655ccb84805f0282081c70393e1009612dc19f8f03053e0e8405a827682830f040d381592ae60502101c3c12aca069ca6184250a3260820aac155110d04361f9810d110d07d61ce8218834f069c09f81cf8782530a0d3c1cf03ea60ec0d3922683eb191432080c6839f174409f805f039e18eca5d41cf8ba6172c2e883c7002e017c5a98969046a04a49f087f1071e04f42a084cb037207d44ba82a1237e45ec0e7855b273e13d4094841306120bccbfd85490a321d4c1b882bf159907d62e585d1078e005c32981eb0ab614744688242834f172c21685d3052216347bd85d1297610bc1e38233073a0a940fa93e1027a32ec0dc83a1083e104457b80b52171063e26f8810825b08cc2b0401d803a04b41a84141aee608ca084cff70ce9019e033813f09960124bf2814080cf009c1c583c9031e069c03393f90bd5019e22583bd26c2009c1cd83c90772063c1c5844d28220e7c1ce813910520494a9880670f9a0424aca88fb2d9211a4153885f0e0650441d5839b242a238416b82e904050ef60c7802707920e2c0d3844d2822005c1df85ab0b5e281a0d3c44d08960e6c0138017116a012419f93f927de1e9425d85e6834313a40d3418f8342063c1de8141827a04fc33d8d37025205021deca17027d063e150818e84070ef4439418f8716009c1cd83c9089a0e7422583ef073e068408385eb0aaa080c3e7818e84075d1c3ba926c831f113457b81a1004e0e6c1e485eb0716112c2269411027220a43ba85ed1b860efc8c88203031d17b601383c900ce04945708c610cee0efc38f88fb0a9917ae1c5844d08960cfc9f78c61096e0efc06e83508343009c0d084cb089a50441e480cd01b6036409c8049067e4fbc5a98ffd096e596a2f3c9ab193900a622480288af7009c2bd40ad84c202b2280c5011ab1178e36081710921109e37284271969173e32a81ea8b7b599c2e045b9887a19922a6cb7d26ae2d9204ec0cd01391456153959d1aba283a228c4512c021cbc23a8ab88a1b1c4c3858bdc8a0b14ac29781ea8a0725dc3c0897c897b13c41d643d789e20f5a24dc4e503c1087e07e821e886f193c328865508c110c62ef800928d110860a5813e882f105cbff4419829e0c4c5ec967b168a053a20bc65524110fae7e6905f07d643fa202d0e711e243c21f5c2ad214d0e267ae90b902ce17ea1b8c49107f6100421b42c9854e0bd4a0c4289805a222c70d41498e2e052213fd52f2ce2140a117c59b01861e6a035c027002e01ac4ca8110842306cc0db8a5883475b3c7d64187836606bc519414b8346052c218818704fe027c144822f0422068c218814b041a000c01380170a1a1b7c4cb8671013e061c1e4850507523e9c8ac851302f60a842f18e5b292214540b390151efa3fca144c2a50fb2052a13fc14b0006265c338802709de581c13f836f07920efc0d1814b004e005c15087a500fa22d213fc27f0346052c218818721ba430c7e394fb21c909fe0d1814b0006265c218820d07223d7c7b082b51e3e08bc91e4211841a08bc2f341bd837a3ec20d1c67109de3d440a580030d29052e0a5862f0ce213bc4b6414b893a10c400a87d6828b18fc8cb411b8a26000cc00410590f211241f940efa3aa0782046c3c7002e1c6400185cd0ba20234090817b028a0b14082811b02960f043a08219046a236409a957307122ac42df844f10f203bc2798ed882bf122c74986c082970b140a5411b820a0514162811b0297108410c411b87460b1418385d10b9a0f1c38c80030e8212f410c823511b2) (ReplayFast.packedGroup 6 0x18444883c7002e00846ec8135087a0024180806d1e16308c05e83c7133e2e0c0da847124fa128a030cca3001206e402f830102c20f1c00b8021062a04f49ac83af0252046c9b087fb1bb20dc485b8f0b1d5e3404041839b14d6254c348405f808a01741e3801705f6017c50991710c59017e1e3804512ca0e44010969f002e017400481b91bb21f743fd895d13fa012c180805f026a022c4438297005a26f41cf83c1069a01842b781f909aa56dc3c4405f878e005c34d403b885a10f4651800900421fec2ad93e123b600ec78591e48077079402381e700f2328c01087fb23b64f84b4f842d009604d400483c7002e00ec6b2805f01ee0fd43088d1b061e0f8c66a40f7887a1e2202fc43d046e0fd43c4403b808e079c03c8ca300421fec8ed93e1085a012c21e8009078e005c01d89fd2b4a1e2201dc04703ce00ec1418079194600843fd91db27c25a7c152842d026e04d4004805f30620f0407b888b1a3503de9f08ca300420f1c02381e72d3e04d400b8d0101ee46840cd80d081ef011c0f380790a3e346a02fc471016a21ea01dc079194600843fd91db27c25a7c152842d009610f40238009078e005c11b846b23ae37745928789194600843fd91db27c20a94216843d001201b4224840f066e08841e08b83098e128c40b87d106d20d0c5ea8bf505962ee2004c02104da00ec00482a518c9002613680090886032201dc4ab00760024221826d0042553c9048fcf054a0a7c07b910321525214865403b80be00ec9f0820d001209bc136802102220a9488090612206194c14f90a90bbe0aac1698c37188e1e7c9ab88510bfd04460a6803b801209bc136805f00421fec2ad93e121ea476c0f5844519d90026137826d023a063c01d8561031e017c03e8079022200ec08e844304de09b4096829f0ca604b4265854123423b3c010969f078e005c004941107360facad28a1b23ae2c62004c5891f26169c19c83610f7a43e4852800920b9044601d818f023a110c137826d00be0084088865506464f8403c969f21121504089941119ee56941cd8d548223047422180212ffd00ee08e8443004200ec0888113a1125ffc827829f1b0652148558f5b04be41da088c11d004209b401d8589026e04d40c7844304de0f1c00b888b04e627840cd8059022611a412a8047053e4d94040802d02220f9416e844f1152079426a411384de04dc09a89e100b2066c0c7805f27c2110c01d8f93004209cc1368cfb0ab61fec445811d0b120f1c2db84c109920f044598d812aca099c125885506120584ad2934f306a03f4089874d0e9e1dbc39485330caa41940f890da807700ec07bc135026e09cc445826d0092110c13783c7002e00849f08cfb13c20f041cd819b00b22b2c4598d4f05120c2411982e11aca044201dc44304da008401d9411249a0e6cb4f93e10bfa01e411b8d1a807709b40c7811d088609bc02f80210b6e12ac64b80f70a06141c18686550a6600ec9f0882f107606bc4ec94eb1e5106be19d80b4831f0474136802118c904760c781af054a09b413d83c7046a005c01d85a30c3e188419f811d2716217c53541af854a110c0109089054200ec1e3818f046a0a94255844304de09b402f8021035e16a41058ced0ab60e9c7f59003087a0aacb388b4c835f094417a82fb0a864e6418e418f854a0536137826d04650476221826d04f60fb201dc03b03ae110c0108f4481930084aa7407f8e321d0201dc1d7088609b4010954f03ae09bc010826d019209840e8825b007e12ac02f85b709be00ec88286551c0a0684283906f1492414201dc05f127a1d9439487690f3a1dac90e87630f1e1dbc26f81d704de008413680c904c207442db82a10076047428385330cb201fc88893f9056a443a08ec1d7004209840e8943b20cd03260eb84ab088609bc136805f0042372c0648f430a06063c01d8f41026e4fe479d8357023a3cf40a68f3e831f075c7a38a490caa068479f40c9804209b422181d70bde017c1378dcb2a9a1d9439485b7031e141c29980c9054259e2064d54d0ec61dbc3c7876b243a1da43ce87650e5216dc28385330cb201fc32d81d7054e3ddc9fc80c8831f0084136844303ae553a064d54d0eca1ca43b4879d0ed648743b1878f0ede16dc28385330cb201fc7bb8f71026e0d5c08e8f73029a3dd203fc03f0202477415581ef00fe0a1c16880c905ee1ebc0d7403b8542110c137826d00be12bc01085b7042e00ec2f78f0f1e263c5c28382ab0cb60b4c299879d105d00ee01085b704c200ec7dd818f1fcd12be010803f09ba09840e884e72876040483a93ff02320aac257947a89cf00842db9067031e444a26ec03f004216dc6e585ef27fe040479b8f79031f141c32d818e895709bc1368021112d110e025826f04da08cc0b9426f84da0f1c00b805d0886011440284ab09ba1604509869b18460f04137851e89bb01146518021078e5a446d8959306c20d5ca498943110e0eecbb944ab873e110e13684ab00420f1c3fd83ef19464224b4f874b0092017400b83c107160e6cbb98a1b046e2aec26e93d32702098c2218e8309cd13769f083c7002e008409a93f9061e475cadd44ab84da328c01084ab0ff6553c7a5836127a613748b88a1920824bea26ec02104da04d409b827319f64f840d48d6905ce15b41848171075112ae0108ca32111))))) (q (q (q (ReplayFast.packedGroup 6 0x63e09a813711160bf41284185804e034c6ee84190303009c036899f031e2e0a0bcc2a5022504561d1803a81d30614186403ba9ea0c3401d80e8821b1f1400594ac81d30a940744107808204543a887c1055e219c88040e982f2041c0748fc1217e42bc0138017025e0c340458b5b1a0103a61868027020e022c04f812f29ea04d421e80471946043422689ab00c60f240628711053e02ec17b8307184648a454480bd01d104360138017025e0c34083808b1a0205e411794f5026e328c086810f081e16fc05a410d81fa49442d380b5081e0f2437483bb10aa517c517410782f208bc097807929ea0c340238ca3004e005c5ab810709f20604224840f07920434147823504ed0a3e00b810f0bea29b41f4410d804e005ca1783bb0986221c500810c846b169c6cf904906ae0c8a0c0c179025e328c18694f5045e011c013801700f22d5c08380c50ae210f411285bf14c6166c0c080b51f8242e47ae8167160e4c545714181818a15c40638062820f04dc0138017046a0ea404a8d01079216fc1db837d020e09dc05a82f703022bda11ac027081e0f2409b8027002e0ea41db80950dd234020bcc047004e005c0978079073e2d5c18684ff07920e2c0038d6527f204dc033839d044253d409a8ca3053e26441d592510f4a0bdc4f08179055a105c29580d282f342a4871817921d908bea7a830d026a04dc0238ca3004e4f8466692410e360c0414f82a5044a0a3c1178235057e0ac4110839d05ee2c944039208857f009c04580ba856309dc17b85a7100e412a117c30d026e04d4651802727c2089466694f5050611c414782a5053e0e841d182b10226034c15f81e71ba219546d0822e83cf079c7e042bf804e01b452e8bad05fe300a11ac12f24821b8c1868137199a01e40238027002e286c235809513ca37fc1f1844e845f19546e8945f2195079e84e9485215d04be186812f030b53d401d412f861a009c15f804701020164097802711b208d4920830105ea0f243738184825f53d4651855b008e079c0408ca3069a08bc14f812e845f02640f5802700da150c6768505036a08bcb3f859315e610721a6c027057e53d421741e7861a04dc01380470e4a2364a7a843d19461134bf3803b2fee079c63084b91ad2227c2ad8e6d01321054031925b14c50d0e470854c867b13041a8880e861b0c3415294f50cf50c36651829f054a0c34a7a8f8d0b4e0cf40208fcb06c23f3a19ec33d1f9e418488181cd21510cf61b0833c861b328c9288541044232341ce94112e1e0e7c1cd95a505ee0c341568fd11fa63edc7df80af0d4a10c2156c2ad20c6414c79a9065015e28aa156c2ad1ede42b40b382ab15c90ab615690ab1eb60cfe352816723f50cf66c68fca864741647e290db055a4282186cfcf1ed6418488183d921510bde1f590fa85e704acb3e42ddaf564d8411942cbaf5614449c283d6852f137c10e93fe828b05146754197874600840cb91d7011a5a7a0cbc6270c4a5e4c1e3801713da186c0cb802102ae25b467d4289ada64d3a0abc3c700be055a0cbc003004233ec1cf83070b4a000c1e3801729c648144e981972cfa022c6804287824e017c91c427b80421fea139c021137509b683190650d4a417a12fd10122061a9487d425b8caa273210bd52f0b72534a0b1c10102c507be31393f2835f171c5fe8df326e9066e5f6967115e2170494b95c682e32bbc5188b1b036616f20a6d00906b6404a096ca5917062f645d5908d180504ae8d583c102565dcc001827b302e0d049f0800900be00841e3806d1bba175c119870100760e9c20f83c70b6e04b45d388092b062972096c7430e8e1f8c3da9169119504ae1e0800304f600249f0977317060f1cab285190d52017c6ee94c3302e00840368cfb2d3e08cc300803b074e04ac2388b6f0bca2c92095c4a710321d1c5d340f7a97e42ca02fc00901ee017c18083c7002e04b40dc814d17060184928812b26b216fc59b807900fa34048148170829b03dc1808009025a300c5ec870f078e01b41e0841e825b0f1c00480f7025a29742db83011012017c00b81b9029a267c167812702564d644878c231a0216fc0cd8171811656920a6c1b9001203dc3ee9336825b002407b805f060206e43ee812d02e23c2c1e3806d029a33f40c7c1b50da222dcaec82cb10321cc45d2417181ee0c040dc80090fba017c036882505f659c40da8bdd0e1a05c4aec412d81ee06e400487dd036a017c180806d216e04d40a79337025a1c34aec882505f605c63af881917a21d1c8a980eb01862e920a6c003007608ca096c1b500da053c99b95d91766206445f874705e603ac05e8c22823b0a9c17d847a81ef0f1c00b800903720804c1980f7000601e403e8387078227f4ad287e681ef05cc1e38017004205a46ec406198060b3c5ec405f823a017c17d8061026a03dcaa98ca300ba0084001807d046e308c37c969f0ff60e6c8b889bd25f602541508500823b0f1c46c82351c521d2c030813501ee0804651800900be0bec180812d029649542ea82a7023a126462c8290825b08044b5816100421fec66b92fb054204740b897bd0b6a364c42a8d9f043a0cf4865411d887a0084af482ed07820ea42248745081d03de004805f06020f1c00b80211122376407b82370e9604468bd8f0b0b6903de448839b01ee0f04bb985b481ef) (ReplayFast.packedGroup 6 0x8499681f300320b6a034c027073a0084b8980a72b2a031c11c888d00d24d84bb98b2107420e3c06780df143a5edca1b40df802e083420787f7184601f41568af6819f008405380c704724d842148027047626dc06f8b4f2ffa1c8a063c0a7004e008468f80c7044a4a4406b85b30032236c32491bf03e6056444683a102b6033c07087228227044c71f40e1865e070415b40c7814e1bf42ad81eb018e04fc412837e818f009c01080a70dfa156c1d2838f074202641ce8d1f0ae210f40ac87cf0a0a38fc763811309d606bc96490871246029455240a7873a121405383a1074a08da053c021014e347c5af80272e260e941ce96b7090a005c106823907020ef448382a9038a24cc17140a7874a06941d0839d2df6367c0b38854804f009c0108b1d014e038400b80211a3e031c5af85870b1e1ad435f8ad109d20e3c1d288df00fa172a070c859018f008468f80a70472161c2c793610566277c11c806926c2279c1784027814e1c5c01382390b1e161c29b81f50ac1009e05380210b16115429083070ae20e840a485b9087a164c68f85b30606009c2c680d32ad20e5a013c303014e00842c584550b72347c2d983a10292164c21e8521060e15c407080c7004215c42e08027108e12ac9778749045e1a9c60940e18606029c010858b08aa16e468f85b30742052421e858709461484183857101c2324458d8c29076e061c05280c327360bf463140e18042347c2b881332592066cb388c1519160e1c23a80e0826700841298185047e04cc1be83df018908fe60a984b05250616578984b0e6504ce010813307d6061411f8475210904ce01080a5074a16747b4847518bd029e01083a10266029c362856905760522099c0210b0e163c68f854b070a156c46d839d090a4d8428e8132870b00842a58d1f013207ac1ce83a5071e0eac0108505090a42ec70190cb21c63dac1dc80870876440c4a787bd0f8e0ddc2ab8559086d0e06a2388da85b708e416d943686ff00841bf855b01320a6c1d083a5073a0ebc7338edf090a14ac036834121766094c06437f8042236c68f42f18b6658e216dc2390d8e4d8211cc233002e08e2105c021041502ce010808d19f501461e180b2803b0b6c7e040078716007423680511186000cb23839f073a13c40bd822d26ca01241068c8d158616ac1cd80d51596132c07e82552112069400389012dbd0b2e7e683851ed1007646180790006012411684f10ee6323402893ef089a0e6c29c854109960bc41bf84c905d60e7c165801d297a00b452492ca86ff127c25197ab2c0a0efa178c539089a0dfc1c084a3093223342e342eb87ce119440742b18bd21ba4a8941d5a7e60ea20d9c1b3056106f60ea82eb037905c60f087630f8e05c43528477211650ac873417183c21d9c4199433291e41fa013c02702e104b6013812c83330bc40cc45d1804e1b42108c0270421061e01381868b970bc44cc430f85e20c3a2e3c2f11a01018e013806281e30bc407844eb804e13aa07fc02701fd0526178814888ab0bc422a43c385e20f0a134c2f104d116e6178880c8b5f0bc430645ab804e1fb22d2c0270fdd0f5601383d488770bc421d4407804e101a0ecc02703b1157e013855e8b070bc42c1453785e214da2d1c02719c916360138ddc833f0bc40cf422985e208a22c5c2f10c15162617892108b0b0bc44d44225804e08922c0c2f10dd515be1788b56833b009c0ce456185e2408a053c2f1014d1556013926a8a9b009c54c454985e21e922a1c2f1143514ce0138bee8a3f0bc4536451985e21d4a159c2f10565141e01392048a07009c4cf450185e2380227cc02729c513a61788c3e89cf0bc42d144dd85e227d226ac2f1143d130e17888aa84d70bc413544af85e21a82044c2f1011105b6178816c8957009c32f44a385e2283224cc2f10c390246178809088f70bc4504446f85e22802235c2f113d911a617889ea83f70bc40fd446585e22772228c027272110c617889948177009c05d442f804e227220fc027113100b6178802c883b009c5294417804e297a20ac027149d0fb60138a5c87d7009c53843e9804e29321f3c2f109a90f960138a6087c7009c52843d9804e29ca1ebc02715390f260138a74878f009c54343b7804e2a6a1c3c02714f90d360138a548647009c516430d804e28d2158c02714610abe0138a9e8527009c532428f804e29da117c02714f5063e0138a80830b009c54b412f804e29e2077c25d01de1ea208ac4bd0461044e2288b930e5e2e32074d0af200e086c76b4005832e0012068d0031e3e3eb48038861202d011e865901322023dac2328962807743c487f88f121cd005e651830d025e00ec0238401051e03a401383a10506045411283f5002e044c246818f045e01e409a843d1a360c2461c8184802f04d40138017061e04c40684047804e04bc074803b071a063c147822f0e46328c11283c900f20c3409a8137008e005c22782ad0922308c157829f0fca0a4a157c30d0076045415283a1050608bc21e811305d90ab609a8027002e280444383bb14da0f9cbe6846e851f0c3401d80e9004e328c112844d08e208bc11a418f81d200ec238822f1946009c1e493650916063c11ac02700da298c062806305fe28520c7c30d1946009c074803b07924d940c7848b0b7e0e841178283022a0c1c21e81790309)) (q (ReplayFast.packedGroup 6 0xea489c844d050e1242025c00502d204fa023c51102f603c2014c0c101d50016001815706f6001409f8449008e00a427c839f000608649b092e12d6d011e001813f000a22d422493e10b5254e48d080d7008e004402696b702965d7c025819701722c8a023c589017500160018005027e0e7c10c80470052052c37e81e9087a4f840cb809f00420f041d1969b276e3b348e68a6301fe2a1435280c30336043464a4047800600141cf82190dfa5ada014ca13247100162d4953927c2065c00185ad116a4a4c0e9804b2b3a001406582568007011c001805f01f5000e0018239008e00a41cf81970362047415c804500ba04ac1d183910a862bdcb7d411d8096011a014c11d0052171c023800301160e7c1794029823a069c00b8028834f0e7c023402981fa0474001827b041a008430b8029039e364c9ff8854823b011c07dc04b0571011e02380fb00060f04b5b9773047103ee02f8017034e16a44d780470006600c10581b1047201f4179811d04ee2d2a023c1a703861c040d98003041609ec19b81bf03f60f0411c804700da09bc1788b8306e2140c3af84c6808f0ae4a0881cb034e0ae40278003008e600c0d981fb07360e2c11c81f903ee13fc26a804f188a03ec6ef8b19093a359432a875b080a00720fdc003307608e20d3c1fb034e000c0fe983b01f507f60fd81a73076084c0fd82b9000606c402396b71bbe013c0fe849d0736359411b961b188a119c58c8655205d084e0fd81a700065fd41c596b683fb000c13d8273113652ea0fdc0030362005c03c823303f61c74100924883f7005c01080030536185c03e93e104f606c4106812b0466002402f837104260bcc6cf8d93034a060409b813511ce0aa40fe92fb10aa1da414081670f3a5bec16881fb051a4c341c69671111624ecb4b82b68537000c13d829b05864f84036800304f604ac0048371044217440c0865305424bea161d3e100da000c13d81b1087a4fe41cd82372c3600241108e410301084e00185b4821b55143a1874723ee2064947895f1955032691c8a130f9d011e1e0810d0006011c0d397732d6e0e7c7b54047819216dc0238003002e00247968391073e40dc815855309125192086c0030472011c0019773021a005c809410d800603ec0018ec30006392c00196b700060ae41c58d6521c6108c7a440c98006008488040478006008488081d7021a03242db820d008e154c6f4800303ae0084109855f2d21084e0eb82b8819316dc10680470aa603246f4404783ae084c1618003041a0084b48838b0722011a161c0030ada0ae411983c107160174bfa853300fa14042ae42138006438a064c1d700060322086c05f057100f605480f7007a0bc419b80210c2e3f0416187c5021a23a417189c8821b0cd47e0403d85e20cdc0108617007a5dcc7e08b630836059c161810d154507461e080f701520bc40e89773066e00842db803d10ea084c3c1830e83a307447e0403d807a38ca0e8c0a905e2010401085b703a24094a5f901c861f272c89b4213a2460d5c88c41d1804216dc4e481d1297e084a07bced5008a25a405482f1066e16d2054c0f70151056678e82f081ef03dc00c8ed518ae259440285b100b2056468f854b06a60e441d180f5111e1b9c37792370a3623f20acced501ee006417885b708860dec0cb90050ace0e8c0219733095a42f207bc0191daa0bc40549005008605642db8443072203dc85e4159900a01642d88d1f0a9603d422686ef02b234da17bcd370af102a68028019038e52441784085810a1d8c3b591930f8e1cfcaa094a7015216842c885e085e3088485742ed841a001c39341558d4a0552171ce1d02ce3e5a16dc2a7051a3caa110c2211da9084e834901d0426448a0a4d4cb2b8e1b6c331408d8c360234090867a811b023430d81212c5a34dc0a4838d1a3e0b6c26583be85b7607409f42c1ace2018a15fd48d044a58aa090c2bf024210b215fc307060610f400c861b0e2e1d0422680c500c60bb4b388ae90b3e0f2215dc017027d067e10e819e856f00846ac42b3802e270a156c045057d0a6e00383ee852716dc2864277826a0c3a11fc021163908be010947e83eb1bd421341f389f65eca0e4c0212f7d071601085d6838700840e441b3804222c20d8c0212d3d06be01081c4835b37bc1f3419f89b63812076c0ed0581066e2228372830f086c6de4185a642133a0b5c02119a9056e22481c282b313bc2d7415589ca47041a292d08267035c7ff411dab760c2426e82a130260552070cdfd0111033606685a481bf06c40d6809a81a312ac5f681b307a9033e7368bd2818f07044148139259610c2053cead07ba3f0a034c4092e91009e246811c8033009c1ce802116425c4c00c819f13d20e841d28f050ac6347c948944d053613b42a38521046e10440108571018a018c5318bed0b3616f486994d280330064010802700d213d4b08846310be031c0539713285a543c1c182392f6e2d3a063c0270032008403484f52c22118c42f813e80d301a401383a5071e00841d09713014e006433d9595087a26ac1ce80c7111a10942ad823902d60d4425a801104ee0bdc2d396fd056a0342063c40f08ce39b4031967118ee31fc2398e3e80d3009c01080190cf6029cb89981a8033029c01380212e2600641dd96408033029c0138021018e01a414d87230472) (q (ReplayFast.packedGroup 6 0x4dc03382ed073a00440368221010a09dc0f586552cf245bc0254085800601dc019803b073a35dc176806d2a9a01640eb813700ce004418b82470466171c0f48095073608dc0d2803f02e23da484290e102ca021203bc03300760bb41ce8d772f39016601981d700760bb41ce8d771f9e016403b954f2d220ab4091827680ef00cc0eb803b00b201e48818fcf026e04d4024886921da0fdca7584bb04d20394001851f1a3d0166001803b05da440c0198fcf126e1d8c3b781d7026e019c09a839d00da08845a9805b1b0a016483090d7120a07c415582a904ce42a412c969110d243b41fb82c9058d00ee019803b0152440c1cf839b1ed6055487d403b80660e7c1cd803b073a004403b86550eb6055485c4077806600ec1cd839f00ee3d747b4832b1e2101de01984df03ae319c1cf84bf03be1d9c41987630f8e00ec1cd8261009a0e2c2bd90e0809b098435291750966247201dc03303ae319c1cf839b1ede43fc1ce838b00ee0042019c0330076405c7d6804d200a02cc1cf8f1e816719540b38117243a213c30186a501530e74008403b802e504405482bb073e0fdc01d8f6f1d363d941988f108077005c1cd80b307160e74008803b0caa02ea01dc03b1fa502ee352833f1f8e3f242a985dd276a46548b640b3a1fe3b847e6833121d502a61cd9411217202a485b839f07160fdc7e08f5d0e5a42ca054c3670441021e1d5802a8067404c15d9411073a004405780171dc6440c1ff8fcf04be00cc5cc829f215101fe00183b91a3d01de05890e680bf0e2c873403b87360e2c6b2803a809700fc88180af07160e6c87390ff0162059c2a2403d8006152a015c0031a3d008600b8eac8027138c8e188668023000c0028ee51fa2004c87b836306ce0d74866910121b20e2c1cf839b21be144423690e51eda43f41068087002240541018909220a350484440118006004c87b8fd1000a3b941b3910106c643341cd90fd073e0e2c7b690e5217a00cca0889c111e2418c87783fd220a073400840139fa200147728033002600846b2889b050643bc88290fd0de6114c1c590e48043004c7e880051dca42f480a821b00424404266835f21b20e7c1cd8f6d21fa061c101816721de441410f8c708043000c0028ee5217a405410d80131fa2052c27891052e6e19340d090ef07ee50247b68203073643f2009d0bd000a3b948668013202a086c15a40139fa20014323910102964414866948500230a7c8554005800600141068017202a42f466b820f0a96418c1008890800b005c80a8375000601b47e88049000e440400b9015007e133417690bd127a1da43ce800521ee4fe409b8135220a1aec03381a106660b4c0f582a721de0c6c15480790472043ca0c85f507ee07d476c858105324104172872304ea1742002c017202a001c8808fd1217a24f43b4879d0ed64874176803f0cb6514c1ad82d321de436415494bd1b0a088c11c4003800a0044001924c8023001400b804b000608649458005002e142410c400989e60eb2002c009000a0f140018011007a04fc21e93e123790046004800504320b1409f40058022012c00280030042004c844803d02f6144c01582090036567412b403d800a0044010916f038e0024025800318ce173caa7402b804200140099089009605ec015801b03fe0952015c0130042001402584bd1e96002479883c1246236649db835904c23d82009c0090096000c09f843d002645ec9f08f0b23ca5a6c25e8c6680274f84001800900960a1c09f8011164602cc03f85172c3a0632004c01100be4f8400986f501662c8c009827b000601b4054804b27c2002478540138006004c8ed93e1001201b40258f0b02b1004e00193e10012012c02d801311220442009c0031c52016c008802b27c2017c009804b000a0084591871902be0f0403b402b807a000c02d93e10012012c0158f0b057a46acb3e403da7c20024001804b23b63c2c015c06d0012000c1e081d1071a00f2008c04b000600443fa814b0a22144c287802b00124f848ed93812bde3c2c85b402b884200461528011073600ac20083fb0782012c0028021027e05dc004815b2bdd00ae1508011073611c4086827b0096000c70380bb27c2012c0028003004225ac26880091e620d94aa74011854200ac31181c9002204341e0827b0096000c97d80c9061203ec1fc813f00123c2c07840fb8006001401083a90096240c9e38e5b1e1605ac1c4402b80960434703801104f6000c150802b0177319c07d855a8057001400183c104f6012c05d9773032203ec97d8eed040a0724949816b005628945f282072bd2059c18e40fba5f648fa05dc0bb0431004608683c104f606c41c580ff0ab603ec008410d88d6348a008d31f002a00449f9804b03e6381c233834f051204fa07dc40301f503fe27d800305420f0413d804b2ee6016c3218d2303e604fc201934e80ff008403f40fb827e02ee0368009017503c6036801700060f0401e40bb8006012c0f5890f166e1114386875f07822cba025c71d009602ec0e240c980be0322065c1212fb103066ed8b788177012c273404d87364042025c5cd009600140b4804d058a0862026c2c5000614d43358583095e14ec2be847b009a276c0c88145000a05a4949816b089a124408d9238809b14d429d857d08f619ac2c1871d000a000c01085650ad6) (ReplayFast.packedGroup 6 0x138c17c949306721ef43e3809102e6083415a8ff320160d841aa94412d22250c1d592308043008c1358506803f068c004c2a5002e0064004804d09fe013c926839f0456093c45a882900a63594236810d053e0334035401d818a15dc5cc4009801242fc7e090af23721ef43e3802b07560064008801d07460e347ae94a7216500760048019002242fc27090af1f820104b998b99053e4272004c019002e0024152839f05760a7c008801d0746007c271804106721f143aa833528ba04640b08ed3020613e488b836521464ff4854401fa19e427c76b832d2191007615280111d5a3f0c7e98fbf006e177c00f83a31f99002602980390042005c02586d30012013c6b28829053e260408681868013014c02580090072052c00b801d1f2600c402a8215053e3fa2018c29f00610156029800900ea0a7c02a40758072052c14f83590da64284a428ecc80ab3d7c84f90570546015439b874d00ea02948ee404b802e0074152804a8063029c76b4021802e007427984fd00950076008829f0042007427984ff09fa3f0c7e98dd1029900860368020803b0a7c00880af1f9e0a9400e8031029a3f4a057c8b5209e014c004810d02f61b4c13e80cd04a9012e018804b053e029a025c031002200e40258ccf053e072c19387c50eaa51741b290a8814f3b4ca428ee680630044057803900963d2c76b90cb1ebe433c018829f0caa427c9f8884f243a0266a2e8fc280ff226c02640539cda004401c8053029601fc0e3861b087a029c677823b013215dc4a340a780a6183c30f80110072052c84493f9014e3f64070885f0982147417480ed1975029e6c982611b3d01fe15280538072048473680c1053e030401c844d0896504400b864d002200e40bc805303ce01fc05b96b7029a4d8484f8ed720ae46bc0b1407f802e193401c84f30ce6056c0af8cbb0dee15f407d807f041a029c0a6909f1dae058c82b4053802e1984766815b02be0d2c029414d89c200e40a6884f0f860c9c19c80371d35053627093f10c063e7c2bb86a5018a0fd485340c1a2de422415394b320820c240b080c10372019a060c011038a154c7a284e11e9646e4548800b8f7a002c3e3808706ed00e615d80390032422406082010cf634dc09f84cb0a2a224413e40c180720aec008916f09c207347a58ff9018207040a683390f8220ec9f881c92082601c18a944881830aec01c916f27a6004406082bb039a3d2c7fc803922de0044270815106721f143e0883b27e2072482083091e8a058419a41cd807200ec2788007057605aa0a8c019057605447a58039009a06be003813e82a300640088039057645bc270869f1ff20ce43e0883b0c0600640a6c011057600e48b793d30183195c6274039857606bc2a084cb027e0064844803924820704c0382f50dce20ac06097ab11220334a9f40c18576150426581c1105639b400881c718a2073432d814d03d500e615d81af00323d1400882a1039204042a084cb027e071c01c89a7075e054462881cd0cb603040a6c21d029a156a0a8c1b902c2004400381511e960ac478f9219201900e615d80191e8a004415081c9020204fc0e88f1f0072073c00394f91e95073e15d82a1027e006484481cf05fa5a94313922f03a9074615d80191e8a004415081c9020204fc0e38151052e31420a8c03f0022139400381511e95073e15d81af00320c2484482a1027e004462881cf046601e40e6802b025246fc1a483611582282c7a5824b09f607cc28c41cf835e0aec00c81c70022314432d82a1027e073c09491bf2366156c0f58ddb0685073e0d782bb0032071c0088c510cb603040e7855a818303040f541cf802231440e3821d029b4d840a641cd857608cc9b0827904c205320d7c2bb27a606bc84141cb802e3b1a0e4d00304c23d6a0e2c73d1ec5070e806825d210106fe60793b883774a4401541b387520df401541b18dae14c426c85c2834f14840f48238834319344e6419fa022067c1cf82b52191067e808802b075600640088f69288a1d8c3e394a721c20e341d9838b2399067628280988007000c15f419b80060b020ccc00304690276001809c8213000c08440678006019a0cbc0030331031600180c480c7000c0314099800602620c8c00317090636001853c81a7000c0694187800616aa066c003019905f6001832882ef000c2034171800607620b5c0032e6d05a6001851a82cb000c205415f800608920adc00313810566001819c82af000c5614155800606ea0a2c0032fe104d6001817c8257000c24141238006091a08ec0031785046e0019096822f000cbd74111800624c2087c0032c910436001960681ff000c63d40fb8006151a078c0030e4503960018c148193000c63740bb80060e1a059c00315e102c60018c8a815b000c61640a980060aba04ac00315b502160018c0c80ef000c641405f8006326202cc003185d01361cf803b8096194c01d82ed00da0884019804d073a35dcaa6876910761dac90e803f06660c2c008839b00b2181408b86030962176c12f9327033e09143d7405980760bb41ce801100663dbc87f80b100bd013601d839d002201b411080331f9e3f4c788839b0d9e0c62025c03b073a004401981d705da01640258fd3003a0e7c7a28f112a161d9c419804d1f9a0ffc1c980ad1f8d012e1cf800300ee016401981d70076)))) (q (q (ReplayFast.packedGroup 6 0x2064020884310de0d040888c7323220dbc0538d38803b007463f40a78a5e14c200ec04b000600745eb40a580e64f12049c04b00ea02c4020806b0222034401f886f18d50076020806b022201d40258aed007e000c00e80d1094a02cc40c87470126025a00ec07501a201ac088803f00962bb4252804110262004b27804f07964e1407f92d91032210c3a38c75079e01cc4da801d2436461405181952be901061e48075064601ac08880d100962bb42528813100204bc0c7964f0796013c226804080eb0584025806b007e000c03a811b0aaa5d242978073102e206403487d10e8e210c05f836d012e2494afa407582c2012c0358111007e000c250881710321f443a38843014a02c4647812f0a5e01d4039809700d20db405f8aa2814b01ac00180a5036a1052052c06b0222128440c874702c200fc0018065082a025e03980e680cb01ac08884a110321d1c40b87d1007e000c03280bb00be01cc341921b01d6032405e8183018602fc22e80e506de16cc1df834106d60da42948aa280cb01ac08884a11032210c4098801009e00fc001852f09a657d4a978599012610bc20f818f01560f941ec80750e721f1c3b094a708ae0f2c1e6828f07924d942238064812714bca9785950b32128440c88430a62205c3e8807300d20db40c180bf08ba4cd48d3945a80eb149c2ba85c0809700fc03a80730095023e088805f031e30642f8974880eb024c035811100961d7c0da808f007e12a440c874701d602f404b80b315ce4f142d98074812f012c0358111036a12a440c874701ce027c467409380d6012c0da808f022200fc04b802b095248a440c86ef0e8e03ac05e80c31a8e024c072409781662b4c0618068811f01ac088803f0956023c05d818f12c22064421852f2632134c1a0817107c9023e03581110ebe12ac01f84a910321d1c07580c3011e017c6398c1906fa4644049c3410a5e4c62047c08f007e14bc048c00301a5023e0358479022212ac25488190e8e03ac06180bd0ebe022c98c8075868201d2045c593299a03242d980e480eb351c015406f803211fc0d940558c4201541f0406b80062f6202ac5790cf5014e001832f1e15013e02780d1009604ac01e803f00062f645ee817d01a60de4189802b115a01cc2229693017a3abc1a08ee32e8a43d45d28887261a3ffc00b85f905b5013e025803f0006025c0da8bdd02fa034c01588ad2d260d045d282fb1ffd012e00184148083188407c403f80062cb201cc08b0b8d00de0158177091e036c24380f1098605d2019c02b0b66036c07a8a13183d00c63c3860f01e100a642d8bf0804b166c3c588470bc2069c2e24023a48a2054426875710261e840da871125564f7492e91ef2772028c080875d2a81008630d8228803b01bc014401b8a46165ca6a401580060694091904c8017048c85d40098d4a00fc3e584b31be9000e0048021002a002c2248019005600448448f45004a000c82081c902020074443801b1e62071c25b84d709720cec62085f31b31007600a80090042006400880032082072401583ab1e8a422400e80db1f4e577c0bd954f0046071c018821d287500c622f93f90065008e010800b0032002400a801d211200ac06d95df02f6553c7d380d901aa0044001904103920b5c1d58f451e1a0e54903943b22de100c22f401b802a0024010800b00324224224802b004a0074443819102d604740ce954e80070054004802100160064844802b0892000c099803104a6006c049833c8017002c00ec0150032014a005c009003a008c00580152a9e008415380372d4a0bf40c583f1026900de004801d0046005400880c50aee002caa7852b1991008eb5e822f054d007600580c50542007400c8010803b013400a80090ae215dc6288c4f1e8a45bc12d8f4a8017031400a8009047e00448448573003a52cc005803d000e0452005c011002a00240e28021029645bc7a28f4b2372002ca2f401d8042052c00482a6802b00ac00a801d011e027c01080090046036c9b285b3006e03d42258129111a042c2af804100720e8c5b640418252042c2af892908520a44225936f0dfe0bf40784039847a12e4125817b047604745ae8aad16fa2c3c5bd4023874a004400a80c50aee0074010843d280e0bf40ac40158746008400e8449005600dc72784c9011e008c018839f081e4b241f980150b4500de06d85b301ae03d2018c13304a1009609882e70265008e0108009073e0074224802b0296100404783f916da008c1c8855f09f224a445a823b18ce044c2dd86bd0f61008e0b781b9142602e40d4854901b60b840c2401f816a42ba00ec01f00120e94010801d02965a441cf8db1002203142bb8023087a06ec156830702b1007e00483a5004200740a59691073e36c4008801f07f2070c0818025020d00761d28011003e00241cf8db1051646e43e28021003a5a4419a802582c20ab4011c3652d8900761d28011003e00241cf8db10516138c17c8021003a1134224803d005608341d591b90f7a1f143e3876d126e3fcca20900b07320df477a893f298a1a945cc9002803b0e94008801f00120e7c6d884e305f20084062801d0aee06848dc87c50eda1ef43f587c7007a00ac227820d0756104c49b80251fe6400c80694412cb20df4805402180720e7c01c83a50022002409f804501e60084016808f1b62) (q (ReplayFast.packedGroup 6 0xbd40d28b6f009601642858c0305fe0fb202cc0d30e0a037c16a82d12cfe18cc21c8bc880a7034c0b2830517d101460698503170659c45538bdc809f018c9ab80ce8093112c44383bb2985011ea4880b505e101060eb8481004a125c3b187c70032185c01583ab00da01bc2249491298a0bc4207803f071a1764a2091430caa451201fc02500da0ccc8bb87b710361d243dd8040805b01245b8813700cd007e017807d00f208b400f85390a7e00b4333814b0cda1884044860f099634642b2803f0c1e0224310801900fa00ac1d1816d05d6603c2348c1f00a100fe0a584cb1f2a186c736801903aa13541328af7033100b60eb8025005e08b400f80190c9a000c00385210d32076c3b4879d005a011c69b803f204e524406283a7035642bc009892f05a9011e00c8003004a001c0eb869903b61da43ce864d087a1134a4890af03360b52016c02d089a112c16e84711cda05dc0cc402d88e201f41168e6d00f2001c2a08d37074e00b40cc403f9a6e60cc2c282dd0199007e01f802f028a05ec001852100da007c0a584ef0fea043c02384930a1e03342c281ab0382034c096847d04fd007e00c81d7004a05140018007054e1a640ed87690f3a5244857801f06360bd41688e5b05525e7414e401f83ae001c012802f0006013ca4890af003e112416e843d00321a640ed87630ede00fc11683d105520602027c01f000e00640eb8699005e00ac0a2822d00fa16fc79588870a3e010e07e8034803f075c0178003045a01e403e80070a8200b400f82631d79007e0eb8007005e01f403c822d0a8200b40018f7b02524724a48801e805b0a9cb32912f082210340168f7b07460e34524809c807f00bc116815e805f05cc0c64025807e01741068081005e006400182ed004a01b4008849b0ed61f0c43382f1043a0634865403f841a00940c6855a806b075c17c800303c2487c72d4025804a083403681d701ed00961068347041a001c0eb895d1e66010c00c895d100a000c10783a3072200ac06e86e70dde05a413680112866416a010c7112689006eba4881b0049004e001801300a600d45d54013807e000c046801b002600845d784f700b659c49ab804f087a11c40d282650275006e73680030606006c5d54035806a308402d40358606006e00d8003175d006e01a801b00a7000c5d6401b80a6006c02c84452e92207c3dc832100b7000c5d2405981ca06e40da8013004211143568085024e1dd40368c23017a49f495a4055817a132c45a843d00da01a2029c3010037006c56e80950e0e111429591df1032210c87481a48037006c027c0032eee2e9200dc003009e11e40698927248a006c40988150f42213402982f51745014e23c87070d0a26c48f788a727721aac7aa877c809f02b49808bac802708340108013000601cc27b40138006034c0098bad004214b401e855b1dc6016c00b96b8802739b4009803f80062eaa009c01d0042004c6be80ad011a01644648095004659c2009ca63003a1c540108035002600fc8b489670f6e008c40d85c900e6560c56b8add270a028404683cb15b207b456f403f802600d4010801d059e000c5d681a5089a00fa009c02b0032007400180211192004c167804f0916189c5d681892e8d013e6188621089a0f8433d84cb05ed004e00e8035000600848b487b70e921ecc3bb88c9003200440db871500e6025c297831f044e027c05184c503d2075c2ca855b0026001c0c68142806b000c27b402180062c9a003c1af009e0a0c926838b073a00ac00380210069001e2788007116a055a027c4f1000e05ac09080348097034c6058c05082e0c945d7404181520c341eb854d2419002e0018041007a002a020c161000600f40918f0b060e06e40298127261a4d6400c80f1005600447e7801718ae050480984e5092a43b4082951302a6208caf440238082012c027843d0045013e21f83c6809710f456a4041887a007401fc03f08e24ac201fc13f238e0ebc0928804803b00740278003019d0076027802b0c420072011c1b9135a04f200ec01d087a013c01180670212064c02a40238756008c035804b036a0104088801d087a013c01f80030822103423883cb094e017c0588073264a14bc69a808b017a015202fc1b50222129c40c88430e8e204c4008073012e03ac0c1928708b611640d8805e8047013c01181b9135a5522011c04f014201ac00e8023087e2baa011c04f0142012c020801d00d600fc015936900ca11e421f807300ee312c17f802280cb10fc643404b803a01ac0278065025e10fc025828f07b60f22032c01d087a01ac0328323087e2b5414740658082063c34180bb003a01ac02788030796012e21f9385051d0106046804e803b013c0468041007e013c035804b00ea034400e8065010e31ac0888aed094a02c49928c110b66036c2268054810f01941d5809280cb00740358111009e0104032808701921d7c03683e0810f019402f806b022201d4068804b15da129440988010166593c1e592d906de010400e88190e8e021c01f807301d6030c07280a52321021e226804e80cb021c047804100d6044403a80d100962bb4252881910861d1c4098801102e1f4401f80972bea14bc039836d064e01943de952525b102962199364811f0104035807501a200fc052803f00d6023c03a8af5022203440258aed094a) (ReplayFast.packedGroup 6 0x166c3ee80070036012c4a28c031792424c2ba88b90a561e140388685107a0024230400b81a61c145e68bf5177e1a147b340098f420b62003c0df01a6166c003809b2cfe0fb2003c0d30b36030c0348a27180500160038009000a00bc09f4009800e0014013803c800f001c09f80050006005c01c8123002e00e400380331bb619ec9f98022800f001400180070012493400e800b001a11342ad8b30803b001400e8003042210f4069801f005a00c4b3d8983029d00c60028003005a0074b388060805b001400191bc803f0014004924d000e000c22680cb16de003471f855b001d0026003843d000a000c63391bc800f001400180170072009c0914005800e001415d40078012001c0028033006a016c0028033004a000c0698009000e1484116804f0b3600b40bd8e810fba57bc24f801f035613bc10b8b82805b000c0698009045a013c2cd80190022001c01a84e30c9a00240038035004a000c0698521041a00c417c83390f8a1e7c19a92ad05a90026002813f0006001400b8025007200cc32d802d0fba0fb460181b906c2069401a800903de0132016c005002e00cc016803880470d8401a400997ba5ddc6054005800a052c003803b008608ac018803500460144a2f888d02060022021c03b0056000c002800701a610f41188043008a015c14986d32d362e0c00d850280af10f4226812100b9011610081968077000c01580050296001c21e8017045a009c0128031006a008c021945f00ae03f48ed88250b8e1bd406640058472001400b807f001a5adcb719361085610a4224803b008a02d201dc0172d6e36d4bc8400d88960ec2002c003047210f401c803b001a112c9b08004804f11340018820803f001c019803506aa0d8c00f80272f5608b47bd405d8006034c848800301a6018c00d841c805b0d84016803480b70d8c013403b873e0fc401d4059802e5ff2025c2670095004e099801280af099c0c04005800a364a029c5ad002501460028d98809f057c00940499ffe004a023c2670e7501160ae801280874d940094041aaea004a01fc24d002500e60029012806f07e40094035800a401a019c005201d00c60028fac805300148084027800a3ae2012c0052009008e0029016803f00148044015a336004a004d00d000b00640088003002a52440eb8005037a0024153801f0296319c00188830ed6487404c909e802b075c002802300120a9c00f814b18ce0e7c201839b0f9e005430d8023000a075c0124023800a04fc0eb800500121f6c153400d81a614ac5ee967102a90026004839f05420024003803a80130a8400683a503ae00140de80030012008c0088435292d0026004800303ae00140de869903ba1dac3e188670021002600683a3000600447e190cf00124322012c8e1033d008e00281d701d1007e002813e801b00640eb8003000a0034a4880e8801b00340019490801b000c0eb8699211e00443b388330ec61f1c00190cf1f863d7c00490c9071a15ec86140058032007c0eb8003000a00ac02693f9297a07bc120839f0716150497192cd164a0b2a002c0030032007c01281d70c2e125c3b388330046003434f80cb2d2a00142bf854f060e06ec2af802b0b660eac181800300320bf44b5922f035a184c02d400d804606ec00680450066157a006c023004a000c0af805d0056036c2d981bb00320034920830103821b9417a922f02660ea409486871056178c007807d08dd003601181d7004a007c001815f00ba06ec013896b00fa003412480370add003600f801903ae185c01280030046057c01585b301b6017401380f112d605740fc800d03760c241258030801b075c12180430019009e0af81bb0056000c1008027237a45ecb4c402780ba036c03e81f909ba282c443830915aa04ca011c023003e032c0018303003200440eb869f004a125c3b388330c2e15fc2a782f901de5a5417e896b04a6305c83c908720f60d840c04023804a000c00f84970ec61f1c00c8023008a001401583ab0722009c0b08a1304ca307c00c81d70c2e00940b9803901fa37b442a402780060094228855f010601ec1bb89c92185008e01481b905f60c04015802703ae12040128003003e125c3b5873f004625ac078823900ae34940204023860206e40eb801f000600ac2408025092e1dac39f80193022183cc198465006a2cdc01191bc806b075c11c82dd019a0102014c0270bf20094001801f092e1da43ce801903ae185c03682a1005239b40e087dd00b201bc01a89c9164a4322014c02703ae1204009801f0032185c0018025008e25ac11c8079005210f4af781292f6e2b02014c0d30526069406f85f90b361064028803f2f6e59fc0144047800618845b7804e8083058400182a105f609441e98d9f2816421c83d835720f9009e0128003003e00640eb86170056010c02081b90602009c4b587dd00fa01e475e84dd0a3e221a013c3010006080433d8027104101060eb82a7003e006430b80250006125c021817f0056034c009859b0ed21e740d280df008e0c6c9208e6d03820b5416887010fba5c3cb3c8dd10552059c28a804100a5011e153800316460c2428a829505b64b2c2e3896b237a19ec02496988063000c00f806d047205740fc827100620f9c3148046806b000c0eb83fb1392396c886803480b7000c17740598026034c2cd831b0602))) (q (ReplayFast.packedGroup 4 0x69406f800700123014605800b003a5ab42208bf68017024400180051cda0c0c6058b3d0a5a10f401e8149007201643644009800a000c0e08e6d00121f7400e4009800a001c17a92410dce002c004801700b2014c8bd804900550026004800b800a0244001843d000e0c040d280df05ea490438081c11cda0c44061859b001a005c02c8139023e04a4005800f02465f5a007c00301be2f2462183b4801b00140488003000e0c040d280df001a11e4010800f0051003600280910006009492086e5038239b46018b370a5a0b3401c8bbb008e476a003c0050122000c18081a505ea490437386e5003200441818e6d000e010400d801d001a30144ac895518162f3c5e080552e92051c00a8813103208f43d088432c520b7c14285510a4a14c200ec2bb0065006e0028003038239b43ee400d800a000c92086e5000e010418081a505ea1b9c0e0843d001a005c159829f054a079445a80530272005401b8129047a00fc1f385f70796006c98991ef102e2ec40718bc48037000c5e48bbb17e22c24991400d800e00260048091000a0bd4736802b009e0124009852b085600e408b95468013001400180910602069417a92410dce39b45e68c0323de015411e8014800f00140018091041a0c040d282f524821c0400c801103820c0c73683110186) (q (ReplayFast.packedGroup 2 0x244878e6d07da070404d871106060c0420b82f5034a0fa406f8685083a1a1c1a684410c622e2c4bd881b07c6000400940098122000c002800724821c6c20b809b0e220c0400d82f5034a0fa44b08479028e22144098b110bf21e8404f9323037e08f400b81e3018e00aa003c003000a39b418181c10602) (ReplayFast.packedGroup 0 0x140018091000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35693 : (runProg 6 (evenMask 217) (s35693,get4 s35693 0) p35693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h74 h76 h86 h88 h90 h92 h94 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7201,(R u1 Z3 1)⟩,⟨Z961,Z4686,Z961,Z961⟩,⟨Z2174,(R (R Z5412 u86 86) u112 112),Z2174,Z2174⟩,⟨(R Z2987 u26 26),(R (R Z6388 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z190 u100 100),(R Z3946 u42 42),(R (R Z7405 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨Z2380,(R Z5739 u112 112),Z2380,Z2380⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R (R Z7564 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5173 u42 42),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2593,Z5980,Z2593,Z2593⟩,⟨Z3264,Z6870,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4422,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),(R Z5296 u42 42),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2779 u38 38),(R (R Z6180 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3531,(R Z6978 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7234 u92 92),(R u65 Z27 65)⟩,⟨Z990,Z4726,Z990,Z990⟩,⟨Z2212,(R Z5491 u42 42),Z2212,Z2212⟩,⟨(R u90 Z3007 90),Z6439,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z249,Z4018,(R (R Z7492 u24 24) u88 88),Z249⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4903,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2475 u40 40),(R Z5820 u42 42),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3182,Z6722,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),Z4250,(R Z7662 u92 92),(R u15 Z531 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5190,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2647,Z6043,Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z6905 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4488 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5314 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2826 63),Z6232,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,Z7028,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7288,(R u1 Z44 1)⟩,⟨Z1026,(R Z4780 u112 112),Z1026,Z1026⟩,⟨Z2248,(R Z5637 u42 42),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6492 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4125 u86 86),(R (R Z7522 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1389 u92 92),(R Z5077 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z5848 u42 42) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3219 94),Z6762,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4296 u86 86),Z7742,(R (R u76 Z616 76) u92 92)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨Z2691,Z6096,Z2691,Z2691⟩,⟨Z3380,Z6927,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4536,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5351 u86 86),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6287,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3637,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R (R Z7317 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1095,Z4802,Z1095,Z1095⟩,⟨Z2338,Z5700,Z2338,Z2338⟩,⟨Z3095,Z6587,Z3095,Z3095⟩⟩,⟨⟨Z354,Z4168,(R (R Z7542 u24 24) u88 88),Z354⟩,⟨(R u94 Z1478 94),Z5116,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2546 49),(R Z5865 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4322,Z7840,Z671⟩,⟨(R u36 Z1832 36),Z5255,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2732 113),(R Z6136 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,(R (R Z6950 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z889 u26 26),Z4640,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2115,(R (R Z5393 u86 86) u112 112),Z2115,Z2115⟩,⟨(R u49 Z2927 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3670,(R Z7135 u74 74),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R (R Z7206 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z967,(R Z4696 u112 112),Z967,Z967⟩,⟨(R Z2184 u74 74),(R Z5416 u86 86),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6394 u24 24) u88 88),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z3984,(R (R Z7409 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z4884 u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2384,(R Z5743 u112 112),Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z6679,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4226 u42 42),(R Z7574 u92 92),(R u65 Z447 65)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5177 u42 42),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2609 49),Z5999,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3268 63),Z6880,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4444 u42 42),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,Z5301,Z1923,Z1923⟩,⟨Z2790,Z6196,Z2790,Z2790⟩,⟨Z3540,Z6996,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7252,(R u65 Z31 65)⟩,⟨Z999,Z4751,Z999,Z999⟩,⟨Z2223,(R Z5503 u112 112),Z2223,Z2223⟩,⟨(R u90 Z3011 90),(R Z6456 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z270 u38 38),Z4026,(R (R Z7498 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1341,Z5061,Z1341,Z1341⟩,⟨(R Z2479 u40 40),Z5831,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3199 u30 30),Z6729,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4256 u86 86),(R Z7674 u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5195 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2663 36),(R (R Z6048 u24 24) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3320,Z6911,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),(R Z4500 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1975 102),(R (R Z5320 u42 42) u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2841 127),(R Z6248 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,Z7036,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R (R Z7293 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1063,(R Z4784 u86 86),Z1063,Z1063⟩,⟨(R u76 Z2272 76),(R Z5656 u42 42),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3063 127),Z6547,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4130,(R (R Z7527 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1399,(R Z5083 u86 86),Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z5852 u42 42),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u94 Z3223 94),Z6775,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4301 u86 86),Z7763,(R u15 Z622 15)⟩,⟨Z1808,Z5220,Z1808,Z1808⟩,⟨(R Z2697 u100 100),(R Z6107 u74 74),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3397,(R (R Z6932 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5359 u86 86) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2886,(R (R Z6296 u24 24) u88 88),Z2886,Z2886⟩,⟨Z3644,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7335 u92 92),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z4827,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2343,(R Z5725 u42 42),Z2343,Z2343⟩,⟨Z3100,Z6607,Z3100,Z3100⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4176 u112 112),(R (R Z7552 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1482 94),(R Z5141 u42 42),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2550 49),(R Z5869 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3251 127),(R Z6819 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4338,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5265,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u113 Z2743 113),(R Z6148 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R (R Z6955 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z4654 u42 42),Z917,Z917⟩,⟨Z2125,(R (R (R Z5399 u42 42) u86 86) u112 112),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,Z7173,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7211 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z973,Z4708,Z973,Z973⟩,⟨(R Z2188 u74 74),Z5459,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2997,(R (R Z6398 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),Z3992,Z7450,(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),(R Z4888 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2397 u112 112),(R Z5747 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4238 u112 112),Z7625,(R Z455 u74 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5181,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6019,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4454 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5305,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2801 u86 86),Z6204,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3555,Z7006,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7260,(R u1 Z36 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4764 u112 112),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2235,Z5508,Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R Z6471 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4034 u112 112),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u102 Z277 102)⟩,⟨Z1350,Z5068,Z1350,Z1350⟩,⟨(R u49 Z2515 49),(R (R Z5839 u42 42) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,(R Z6739 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z4268 u86 86),(R Z7680 u92 92),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5201 u42 42) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2667 36),Z6063,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3326,Z6916,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z4522,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R Z5340 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z7043 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3849,Z7305,Z88⟩,⟨(R Z1070 u86 86),(R Z4791 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z5684,Z2295,Z2295⟩,⟨Z3084,Z6555,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z334 79),Z4142,(R (R Z7533 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5087 u86 86),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u113 Z2538 113),Z5856,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z6790,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4306 u86 86),Z7784,(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),Z5241,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3417,Z6937,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4552,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2102,(R Z5365 u86 86),Z2102,Z2102⟩,⟨(R u104 Z2897 104),Z6312,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3654,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3880,Z7389,(R u36 Z148 36)⟩,⟨Z1168,Z4846,Z1168,Z1168⟩,⟨Z2348,Z5730,Z2348,Z2348⟩,⟨Z3111,Z6619,Z3111,Z3111⟩⟩,⟨⟨(R u104 Z386 104),Z4186,(R (R Z7556 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1493,Z5145,Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R Z5959 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3255 127),Z6839,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4352,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1885,(R Z5288 u112 112),Z1885,Z1885⟩,⟨Z2753,(R Z6159 u74 74),Z2753,Z2753⟩,⟨Z3500,Z6961,Z3500,Z3500⟩⟩,⟨⟨Z940,(R Z4662 u42 42),Z940,Z940⟩,⟨Z2134,(R (R Z5404 u86 86) u112 112),Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,Z7186,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7228 u92 92),(R u65 Z23 65)⟩,⟨Z980,(R Z4716 u112 112),Z980,Z980⟩,⟨Z2198,Z5463,Z2198,Z2198⟩,⟨Z3003,Z6412,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z238 65),Z4005,Z7484,(R u65 Z238 65)⟩,⟨Z1273,Z4897,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5751,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6715,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4243,(R Z7652 u92 92),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6032 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R Z6899 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4468,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),(R Z5309 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),Z6220,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3581,Z7015,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,Z7281,(R u1 Z40 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4768 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2240,(R Z5633 u42 42),Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R Z6482 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4046,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u102 Z291 102)⟩,⟨Z1366,Z5072,Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R Z5844 u42 42),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R (R Z6750 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4284 u86 86),Z7736,(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5205 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2682,Z6084,Z2682,Z2682⟩,⟨Z3372,(R Z6920 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4528 u42 42),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2009 104),(R Z5346 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z6276,Z2860,Z2860⟩,⟨Z3619,(R Z7065 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7311 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1075,(R (R Z4795 u86 86) u112 112),Z1075,Z1075⟩,⟨Z2317,Z5693,Z2317,Z2317⟩,⟨Z3089,Z6566,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R (R Z7537 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1465,Z5097,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z5861,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3239 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4311 u86 86),Z7794,(R u79 Z658 79)⟩,⟨(R u36 Z1822 36),Z5246,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2717 49),(R (R Z6124 u74 74) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,Z6945,Z3455,Z3455⟩⟩,⟨⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2108 u42 42),(R (R Z5369 u86 86) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,Z6344,Z2912,Z2912⟩,⟨Z3663,(R (R Z7115 u74 74) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3885,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u76 Z175 76)⟩,⟨(R Z1177 u88 88),Z4854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R (R Z5734 u42 42) u112 112),Z2364,Z2364⟩,⟨(R Z3120 u92 92),Z6656,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4191 u86 86),(R (R Z7560 u24 24) u88 88),(R u104 Z397 104)⟩,⟨(R u94 Z1530 94),Z5167,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2574 113),Z5967,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3259 127),Z6851,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4360,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1896 u38 38),(R Z5292 u42 42),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6172,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,Z6968,Z3517,Z3517⟩⟩,⟨⟨Z950,Z4676,Z950,Z950⟩,⟨Z2165,(R (R Z5408 u86 86) u112 112),Z2165,Z2165⟩,⟨Z2965,(R (R Z6382 u24 24) u88 88),Z2965,Z2965⟩,⟨Z3719,Z7193,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7202 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z964,Z4688,Z964,Z964⟩,⟨Z2176,(R (R Z5413 u86 86) u112 112),Z2176,Z2176⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6389 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z194,Z3978,(R (R Z7406 u24 24) u88 88),Z194⟩,⟨Z1247,(R Z4879 u112 112),Z1247,Z1247⟩,⟨Z2381,Z5740,Z2381,Z2381⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4210,(R (R Z7565 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5174 u42 42) u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2594,(R Z5983 u92 92),Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z6875,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4424,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),(R Z5297 u42 42),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,Z6184,Z2781,Z2781⟩,⟨Z3533,(R Z6979 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7235 u92 92),(R u65 Z28 65)⟩,⟨(R Z993 u24 24),Z4728,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2214,(R Z5492 u42 42),Z2214,Z2214⟩,⟨Z3008,Z6444,Z3008,Z3008⟩⟩,⟨⟨Z258,Z4020,(R (R Z7495 u24 24) u88 88),Z258⟩,⟨(R u90 Z1323 90),(R Z5057 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2476 u40 40),(R Z5821 u42 42),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3185,Z6725,Z3185,Z3185⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4252,(R Z7664 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5191,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2652,Z6044,Z2652,Z2652⟩,⟨(R Z3316 u112 112),Z6907,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z752 79),Z4492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5315 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2834 127),Z6235,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,Z7031,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7290,(R u1 Z45 1)⟩,⟨Z1038,Z4781,Z1038,Z1038⟩,⟨(R u36 Z2250 36),(R Z5639 u112 112),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4126 u86 86),(R (R Z7523 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1390 u92 92),(R Z5080 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z5849 u42 42) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,Z6764,Z3220,Z3220⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R Z4298 u86 86) u112 112),Z7745,(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u36 Z1770 36),(R Z5215 u42 42),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2694 u100 100),Z6100,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,Z6929,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z792 79),(R Z4538 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5355 u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6288,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R (R Z7318 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4806 u42 42),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2339,(R Z5702 u112 112),Z2339,Z2339⟩,⟨Z3096,Z6591,Z3096,Z3096⟩⟩,⟨⟨(R Z374 u24 24),Z4170,(R (R Z7543 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u94 Z1479 94),(R Z5120 u42 42),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2547 49),Z5866,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,Z4324,Z7843,Z676⟩,⟨(R u36 Z1833 36),Z5256,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2733 113),(R Z6139 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R (R Z6951 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z904 90),Z4646,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2116,(R Z5395 u86 86),Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3680,(R Z7142 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R (R Z7207 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨(R Z2185 u74 74),(R Z5417 u86 86),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2992,(R (R Z6395 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u86 86),(R (R Z7410 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R (R Z4885 u42 42) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2391 102),Z5744,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3151 127),Z6683,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4232,(R Z7576 u92 92),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5178,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),Z6881,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4448,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5302,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2791 102),Z6199,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3542,Z6998,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7254,(R u65 Z32 65)⟩,⟨Z1000,(R Z4752 u86 86),Z1000,Z1000⟩,⟨Z2224,(R Z5504 u112 112),Z2224,Z2224⟩,⟨Z3012,(R Z6459 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R Z271 u38 38),Z4028,(R (R Z7499 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨(R u49 Z2509 49),(R Z5834 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3200 u30 30),(R Z6731 u74 74),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4262 u86 86),(R Z7675 u92 92),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5196 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),Z6051,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3321,Z6913,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨Z1977,(R (R Z5323 u86 86) u112 112),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,(R Z7037 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,Z7294,(R u65 Z67 65)⟩,⟨Z1064,(R Z4786 u86 86),Z1064,Z1064⟩,⟨(R u76 Z2278 76),Z5657,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3068,Z6548,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R (R Z7528 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1401,(R (R Z5084 u86 86) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2535 113),(R Z5853 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3224,Z6776,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4302 u86 86),Z7766,(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z5235,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),(R Z6108 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3399,Z6933,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4546,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z5360 u86 86),Z2083,Z2083⟩,⟨(R u104 Z2888 104),Z6299,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3645,(R (R (R Z7090 u24 24) u74 74) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z3877,(R Z7339 u92 92),Z139⟩,⟨(R Z1153 u24 24),(R Z4831 u42 42),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2344,Z5727,Z2344,Z2344⟩,⟨Z3105,Z6611,Z3105,Z3105⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4178,(R (R Z7553 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),Z5142,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2551 49),(R Z5870 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3252 127),(R Z6820 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4342 u42 42),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5266,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2744 113),(R Z6151 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R (R Z6956 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z922,(R Z4656 u42 42),Z922,Z922⟩,⟨Z2130,(R (R Z5400 u42 42) u86 86),Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,(R (R Z7174 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7212 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z974,(R Z4710 u112 112),Z974,Z974⟩,⟨Z2189,(R Z5460 u112 112),Z2189,Z2189⟩,⟨(R u90 Z2998 90),(R (R Z6399 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,Z7451,(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R Z4890 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5748 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4240 u112 112),Z7630,(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5182,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6023,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R Z6888 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4456 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1955 102),Z5306,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z6212,Z2806,Z2806⟩,⟨Z3560,Z7007,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7262,(R u1 Z37 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4765,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2236,(R Z5601 u42 42),Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R Z6472 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4036 u112 112),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u102 Z282 102)⟩,⟨Z1355,(R Z5069 u112 112),Z1355,Z1355⟩,⟨(R u49 Z2518 49),(R Z5840 u42 42),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3210 94),(R Z6744 u74 74),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4270 u86 86),(R Z7682 u92 92),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5202 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,Z6071,Z2669,Z2669⟩,⟨Z3327,Z6917,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),Z4524,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),(R Z5341 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z6271,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R Z7044 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R (R Z7307 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R (R Z4792 u42 42) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2300,(R (R Z5689 u42 42) u112 112),Z2300,Z2300⟩,⟨Z3085,Z6559,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z340 79),Z4144,(R (R Z7534 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5091,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2539 113),(R Z5857 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3235 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4308 u86 86),Z7788,(R u79 Z648 79)⟩,⟨Z1817,(R Z5243 u112 112),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,Z6942,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4622 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2104 u42 42),(R (R Z5366 u42 42) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 Z2899 104),Z6328,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3656,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,Z7392,(R u36 Z160 36)⟩,⟨Z1171,Z4851,Z1171,Z1171⟩,⟨Z2351,Z5731,Z2351,Z2351⟩,⟨Z3114,Z6623,Z3114,Z3114⟩⟩,⟨⟨Z390,Z4188,(R (R Z7557 u24 24) u88 88),Z390⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨(R u113 Z2571 113),(R Z5960 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3256 127),Z6843,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4354 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1892 u38 38),Z5289,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2757,(R Z6163 u74 74),Z2757,Z2757⟩,⟨Z3505,Z6962,Z3505,Z3505⟩⟩,⟨⟨Z941,(R Z4664 u42 42),Z941,Z941⟩,⟨Z2135,(R Z5405 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3704,(R (R Z7188 u24 24) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7229 u92 92),(R u65 Z24 65)⟩,⟨Z984,(R Z4718 u112 112),Z984,Z984⟩,⟨Z2203,Z5486,Z2203,Z2203⟩,⟨(R u90 Z3004 90),Z6416,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4006,Z7486,(R u65 Z239 65)⟩,⟨Z1280,(R Z4898 u112 112),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5752,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4244,(R Z7656 u92 92),(R (R Z484 u26 26) u42 42)⟩,⟨Z1606,(R Z5187 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6036,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),Z6901,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5310,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2815 63),Z6223,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3582,Z7023,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7283,(R u1 Z41 1)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4771,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2241,(R (R Z5634 u42 42) u112 112),Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6483 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4048,(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z294 u86 86)⟩,⟨Z1381,(R Z5073 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z5845 u42 42),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,Z6754,Z3215,Z3215⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (R Z4288 u42 42) u86 86),Z7737,(R u76 (R Z613 u74 74) 76)⟩,⟨(R u102 Z1755 102),(R Z5206 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2684,Z6087,Z2684,Z2684⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),Z4530,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),(R (R Z5348 u86 86) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,Z6279,Z2870,Z2870⟩,⟨Z3620,(R Z7066 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R (R Z7312 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1082,(R Z4796 u86 86),Z1082,Z1082⟩,⟨Z2318,(R Z5694 u112 112),Z2318,Z2318⟩,⟨Z3091,Z6568,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R (R Z7538 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1468 u30 30),Z5099,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2543 49),Z5862,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4312 u86 86),Z7795,(R u79 Z659 79)⟩,⟨(R u36 Z1826 36),Z5247,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2719 49),(R Z6131 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R (R Z6946 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z886 u26 26),(R Z4634 u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2110,(R Z5370 u86 86),Z2110,Z2110⟩,⟨(R u49 Z2914 49),Z6348,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3665,(R Z7128 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3886,(R (R Z7401 u24 24) u88 88),(R u76 Z178 76)⟩,⟨(R Z1179 u88 88),(R Z4855 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5735 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3121 u92 92),Z6659,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4192 u86 86),(R (R Z7561 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5168 u112 112),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2575 113),Z5968,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),Z6852,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4362,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z5293 u42 42),Z1897,Z1897⟩,⟨(R Z2776 u38 38),Z6176,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3524,(R Z6972 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z951,(R Z4678 u112 112),Z951,Z951⟩,⟨Z2168,(R Z5409 u86 86),Z2168,Z2168⟩,⟨Z2966,(R (R Z6383 u24 24) u88 88),Z2966,Z2966⟩,⟨Z3721,Z7196,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u1 Z5 1)⟩,⟨Z965,Z4692,Z965,Z965⟩,⟨Z2179,(R (R Z5414 u86 86) u112 112),Z2179,Z2179⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6390 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z3980,(R (R Z7407 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1248,Z4881,Z1248,Z1248⟩,⟨(R u102 Z2382 102),Z5741,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),Z6675,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4212,(R (R Z7566 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u94 Z1542 94),(R Z5175 u42 42),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2597 49),Z5991,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z6878,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4426,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),(R Z5299 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R Z6188 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3536,(R Z6980 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R Z7236 u92 92),(R u65 Z29 65)⟩,⟨(R Z995 u24 24),Z4730,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2217,(R Z5493 u42 42),Z2217,Z2217⟩,⟨(R u90 Z3009 90),Z6448,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z261,(R Z4022 u42 42),(R (R Z7496 u24 24) u88 88),Z261⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5058,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2477,(R Z5824 u112 112),Z2477,Z2477⟩,⟨Z3194,Z6727,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4254 u86 86),(R Z7665 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨Z2658,(R (R Z6046 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4496,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5316 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,Z7032,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7291,(R u65 Z62 65)⟩,⟨Z1046,Z4782,Z1046,Z1046⟩,⟨(R u36 Z2259 36),Z5641,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3061 127),Z6536,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4127 u86 86),(R (R Z7525 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1392 u92 92),(R (R Z5081 u42 42) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2532 113),(R Z5850 u42 42),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3221 94),(R (R Z6765 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z618,(R (R Z4299 u86 86) u112 112),Z7747,Z618⟩,⟨(R u36 Z1771 36),(R Z5218 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2695,(R Z6103 u74 74),Z2695,Z2695⟩,⟨Z3393,Z6930,Z3393,Z3393⟩⟩,⟨⟨Z811,(R Z4540 u112 112),Z811,Z811⟩,⟨(R u104 Z2066 104),(R Z5357 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6292,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3641,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R (R Z7319 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4810,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2340,(R Z5703 u112 112),Z2340,Z2340⟩,⟨Z3097,Z6595,Z3097,Z3097⟩⟩,⟨⟨(R Z375 u40 40),Z4172,(R (R Z7544 u24 24) u88 88),(R Z375 u40 40)⟩,⟨(R u94 Z1480 94),Z5125,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2548 49),Z5867,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,Z4326,Z7849,Z682⟩,⟨(R u36 Z1834 36),(R Z5261 u42 42),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2738 113),(R Z6140 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R (R Z6953 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z905 90),Z4648,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2119,(R Z5396 u86 86),Z2119,Z2119⟩,⟨(R u113 Z2940 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3683,(R Z7163 u74 74),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R (R Z7209 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨(R Z2186 u74 74),Z5440,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2994,(R (R Z6396 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u86 86),(R Z7411 u92 92),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z4886 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2392 102),Z5745,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3152 127),Z6691,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4234,Z7591,(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6011,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R Z6884 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4450,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5303 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2793 102),Z6200,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3543,Z6999,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,Z7255,(R u65 Z34 65)⟩,⟨Z1006,Z4757,Z1006,Z1006⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨Z3018,(R Z6460 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),Z4030,(R (R Z7500 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1344,(R Z5066 u42 42),Z1344,Z1344⟩,⟨(R u49 Z2510 49),Z5836,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3201 u30 30),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4264 u86 86),(R Z7676 u92 92),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5197 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6052,Z2665,Z2665⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),Z4504,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1989,(R Z5325 u86 86),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R (R (R Z7039 u24 24) u74 74) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7295 u92 92),(R u65 Z68 65)⟩,⟨Z1065,(R Z4787 u86 86),Z1065,Z1065⟩,⟨(R u76 Z2284 76),(R Z5659 u112 112),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3071,Z6551,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),Z4138,(R (R Z7529 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1403,(R Z5085 u86 86),Z1403,Z1403⟩,⟨(R u113 Z2536 113),Z5854,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),Z6777,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4303 u86 86),Z7767,(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),Z5236,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),(R Z6112 u74 74),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3412,(R Z6934 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R Z5361 u86 86),Z2095,Z2095⟩,⟨(R u104 Z2891 104),(R Z6303 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3647,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7341 u92 92),Z141⟩,⟨(R Z1154 u24 24),(R Z4834 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2345,(R Z5728 u112 112),Z2345,Z2345⟩,⟨Z3108,Z6612,Z3108,Z3108⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4180,(R (R Z7554 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R Z5871 u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),(R Z6824 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4344 u42 42),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5267,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u113 Z2745 113),(R Z6152 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R (R Z6957 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z937,(R (R Z4658 u42 42) u112 112),Z937,Z937⟩,⟨Z2131,(R (R Z5401 u42 42) u86 86),Z2131,Z2131⟩,⟨(R u113 Z2952 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,Z7183,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7213 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z978,(R Z4712 u112 112),Z978,Z978⟩,⟨Z2192,Z5461,Z2192,Z2192⟩,⟨(R u90 Z3001 90),(R Z6404 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4002,Z7452,(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R Z4894 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6713 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4241,(R Z7643 u92 92),(R (R Z481 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6028,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3274 63),(R Z6891 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4460,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1956 102),(R Z5307 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2808 63),Z6215,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,Z7010,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,Z7263,(R u1 Z38 1)⟩,⟨(R Z1019 u88 88),Z4766,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2237,(R Z5604 u112 112),Z2237,Z2237⟩,⟨(R u63 Z3036 63),(R Z6475 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4038,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u102 Z286 102)⟩,⟨Z1356,Z5070,Z1356,Z1356⟩,⟨(R u49 Z2524 49),(R Z5841 u42 42),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3212 94),(R Z6745 u74 74),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4272 u86 86),(R Z7683 u92 92),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5203 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,Z6072,Z2678,Z2678⟩,⟨Z3328,(R (R Z6918 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),(R Z4525 u42 42),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),(R Z5344 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6272,Z2855,Z2855⟩,⟨Z3617,(R Z7050 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z4793 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2304,(R Z5690 u42 42),Z2304,Z2304⟩,⟨Z3086,Z6563,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),Z4146,(R (R Z7535 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5095 u42 42),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2540 113),(R Z5859 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4309 u86 86),Z7791,(R u79 Z656 79)⟩,⟨(R u36 Z1820 36),Z5244,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2707 49),(R Z6120 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,Z6943,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4624 u42 42),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2105 u42 42),(R Z5367 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 Z2902 104),Z6335,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3658,(R (R Z7113 u74 74) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3883,Z7395,(R Z162 u12 12)⟩,⟨Z1174,(R Z4852 u42 42),Z1174,Z1174⟩,⟨Z2352,(R Z5732 u42 42),Z2352,Z2352⟩,⟨Z3118,Z6624,Z3118,Z3118⟩⟩,⟨⟨(R u104 Z392 104),(R Z4189 u86 86),(R (R Z7558 u24 24) u88 88),(R u104 Z392 104)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5147,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2572 113),Z5963,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),Z6844,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4356 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1893 u38 38),Z5290,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R Z6164 u74 74),Z2764,Z2764⟩,⟨Z3506,Z6965,Z3506,Z3506⟩⟩,⟨⟨Z948,(R Z4668 u42 42),Z948,Z948⟩,⟨Z2163,(R Z5406 u86 86),Z2163,Z2163⟩,⟨(R u113 Z2958 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3706,(R Z7190 u92 92),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7230 u92 92),(R u65 Z25 65)⟩,⟨Z985,(R Z4720 u112 112),Z985,Z985⟩,⟨Z2205,(R Z5488 u42 42),Z2205,Z2205⟩,⟨Z3005,Z6428,Z3005,Z3005⟩⟩,⟨⟨Z244,Z4007,(R (R (R Z7489 u24 24) u88 88) u92 92),Z244⟩,⟨Z1287,(R Z4899 u112 112),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5818 u42 42),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z6719 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4246,(R Z7657 u92 92),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5188 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),Z6040,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),Z6902,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4472,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5311,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2823 63),Z6227,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3585,Z7025,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,Z7284,(R u1 Z42 1)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨Z2242,(R Z5635 u42 42),Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R Z6487 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4122,(R (R (R Z7510 u24 24) u88 88) u92 92),Z300⟩,⟨Z1382,(R Z5075 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z5846 u42 42),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3216 94),Z6759,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z4292 u86 86),Z7738,(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u102 Z1756 102),(R Z5207 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2686,Z6091,Z2686,Z2686⟩,⟨Z3376,Z6923,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z787 79),Z4532,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2013 104),(R Z5349 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2880 u40 40),Z6280,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,(R (R (R Z7068 u24 24) u74 74) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R (R Z7315 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1083,(R Z4797 u86 86),Z1083,Z1083⟩,⟨Z2319,Z5695,Z2319,Z2319⟩,⟨Z3092,Z6571,Z3092,Z3092⟩⟩,⟨⟨Z349,(R Z4162 u42 42),(R (R Z7540 u24 24) u88 88),Z349⟩,⟨(R Z1470 u30 30),Z5100,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2544 49),(R Z5863 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3242 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4318,Z7812,(R u79 Z660 79)⟩,⟨(R u36 Z1827 36),(R Z5251 u42 42),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2727 113),(R Z6132 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z887,(R Z4636 u112 112),Z887,Z887⟩,⟨Z2112,(R Z5371 u86 86),Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3666,(R Z7129 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3895,(R (R Z7402 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R Z1180 u88 88),Z4856,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5736 u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3122 u92 92),Z6663,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z406,Z4202,(R (R Z7562 u24 24) u88 88),Z406⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5169,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2576 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3261 127),Z6853,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),(R (R Z5294 u42 42) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),(R (R Z6178 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3525,(R Z6973 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z952,(R Z4680 u112 112),Z952,Z952⟩,⟨Z2170,(R Z5410 u86 86),Z2170,Z2170⟩,⟨Z2976,(R (R Z6384 u24 24) u88 88),Z2976,Z2976⟩,⟨Z3722,Z7198,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R (R Z7205 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z966,(R Z4694 u112 112),Z966,Z966⟩,⟨Z2183,(R Z5415 u86 86),Z2183,Z2183⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6392 u24 24) u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z201 1),Z3982,(R (R Z7408 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1256 u26 26),(R Z4883 u42 42),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2383 102),Z5742,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3137 63),Z6676,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R Z7573 u92 92),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5176 u42 42),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2598 49),Z5996,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),Z6879,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4428,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1907 102),Z5300,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2787 102),Z6195,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3538,Z6992,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7248,(R u65 Z30 65)⟩,⟨(R Z996 u24 24),Z4732,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2218,(R Z5495 u112 112),Z2218,Z2218⟩,⟨(R u90 Z3010 90),(R Z6455 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z264,(R Z4024 u42 42),(R (R Z7497 u24 24) u88 88),Z264⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5060,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R Z2478 u40 40),(R Z5828 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,Z6728,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4255 u86 86),(R Z7673 u92 92),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5193 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R (R Z6047 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3318,Z6909,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4498 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1969 102),(R Z5319 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),Z6244,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3594,Z7034,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,Z7292,(R u65 Z64 65)⟩,⟨Z1048,Z4783,Z1048,Z1048⟩,⟨Z2271,(R Z5648 u112 112),Z2271,Z2271⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4128 u86 86),(R (R Z7526 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1393,(R Z5082 u86 86),Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R Z5851 u42 42),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u94 Z3222 94),(R Z6767 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4300 u86 86) u112 112),Z7760,(R u15 Z621 15)⟩,⟨Z1791,Z5219,Z1791,Z1791⟩,⟨(R Z2696 u100 100),(R Z6104 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3395,Z6931,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4542,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5358 u86 86),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6294 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3642,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,Z7330,(R u65 Z129 65)⟩,⟨Z1129,Z4811,Z1129,Z1129⟩,⟨Z2342,Z5705,Z2342,Z2342⟩,⟨Z3099,Z6600,Z3099,Z3099⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4174 u112 112),(R (R Z7545 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1481 94),Z5140,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2549 49),Z5868,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4328,Z7852,Z689⟩,⟨(R u36 Z1838 36),(R Z5264 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),(R Z6147 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R (R Z6954 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z913 u86 86),(R Z4652 u42 42),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2122,(R (R Z5397 u42 42) u86 86),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3684,(R Z7170 u74 74),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R (R Z7210 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z972,Z4706,Z972,Z972⟩,⟨(R Z2187 u74 74),(R Z5457 u42 42),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u90 Z2995 90),(R (R Z6397 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,(R Z7432 u92 92),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),(R Z4887 u42 42),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2394 102),Z5746,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3153 127),Z6695,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4236,Z7595,(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5180,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6015,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),(R Z6885 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4452,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5304,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2796 102),Z6203,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3553,Z7004,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z7256,Z35⟩,⟨Z1012,Z4763,Z1012,Z1012⟩,⟨Z2230,Z5507,Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R Z6463 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4032,(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z273 u38 38)⟩,⟨Z1349,Z5067,Z1349,Z1349⟩,⟨(R u49 Z2511 49),(R Z5838 u42 42),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,(R Z6738 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),(R Z7679 u92 92),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5200 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2666 36),(R Z6056 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3325,Z6915,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z4510,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R Z5326 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6260,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R (R Z7041 u74 74) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,Z7304,(R u65 Z71 65)⟩,⟨Z1069,(R Z4788 u86 86),Z1069,Z1069⟩,⟨(R (R Z2289 u100 100) u112 112),Z5682,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3075,Z6552,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z331 79),Z4140,(R (R Z7530 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1412,(R Z5086 u86 86),Z1412,Z1412⟩,⟨(R u113 Z2537 113),Z5855,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4304 u86 86),Z7768,(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R Z5240 u42 42),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2700,Z2700⟩,⟨Z3413,Z6936,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4550,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2096,(R Z5362 u86 86),Z2096,Z2096⟩,⟨Z2896,Z6311,Z2896,Z2896⟩,⟨Z3652,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z147,Z3879,Z7386,Z147⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨Z2347,Z5729,Z2347,Z2347⟩,⟨Z3109,Z6615,Z3109,Z3109⟩⟩,⟨⟨Z380,Z4184,(R (R Z7555 u24 24) u88 88),Z380⟩,⟨Z1491,(R Z5144 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z5872,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R Z6826 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4350,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1871,(R Z5285 u42 42),Z1871,Z1871⟩,⟨Z2750,(R Z6155 u74 74),Z2750,Z2750⟩,⟨Z3498,(R (R Z6958 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z939,(R (R Z4660 u42 42) u112 112),Z939,Z939⟩,⟨Z2133,(R (R Z5402 u42 42) u86 86),Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,Z7184,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7214 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z979,(R Z4714 u112 112),Z979,Z979⟩,⟨Z2197,Z5462,Z2197,Z2197⟩,⟨Z3002,Z6411,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),Z4004,Z7459,(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),Z4895,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5750,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6714,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4242,(R Z7649 u92 92),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6031 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R Z6898 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4466,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),(R Z5308 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2811 63),Z6219,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,Z7014,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z7269,(R u1 Z39 1)⟩,⟨(R Z1020 u92 92),Z4767,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2238,Z5606,Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R Z6479 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4040,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u102 Z288 102)⟩,⟨Z1361,Z5071,Z1361,Z1361⟩,⟨(R u113 Z2525 113),(R (R Z5843 u42 42) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3213 94),(R Z6746 u74 74),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4282 u86 86),(R Z7685 u92 92),(R u76 Z609 76)⟩,⟨Z1712,(R (R Z5204 u86 86) u112 112),Z1712,Z1712⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),(R Z4526 u42 42),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2007 104),(R (R Z5345 u42 42) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6275,Z2859,Z2859⟩,⟨Z3618,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R (R Z7310 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z4794 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2316,(R Z5691 u42 42),Z2316,Z2316⟩,⟨Z3087,Z6564,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R (R Z7536 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨Z2541,Z5860,Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4310 u86 86),Z7793,(R u79 Z657 79)⟩,⟨(R u36 Z1821 36),Z5245,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2712 49),(R (R Z6123 u74 74) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,Z6944,Z3452,Z3452⟩⟩,⟨⟨Z864,Z4630,Z864,Z864⟩,⟨(R Z2107 u42 42),(R Z5368 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2907 u88 88),Z6343,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3661,(R (R Z7114 u74 74) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3884,(R (R Z7398 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R Z1176 u88 88),Z4853,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2358,(R Z5733 u42 42),Z2358,Z2358⟩,⟨(R Z3119 u92 92),Z6628,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4190 u86 86),(R (R Z7559 u24 24) u88 88),(R u104 Z394 104)⟩,⟨(R u94 Z1529 94),(R Z5165 u42 42),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2573 113),Z5964,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),Z6845,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4358,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1894 u38 38),Z5291,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R Z6168 u74 74),Z2768,Z2768⟩,⟨Z3510,Z6966,Z3510,Z3510⟩⟩,⟨⟨Z949,(R Z4672 u42 42),Z949,Z949⟩,⟨Z2164,(R Z5407 u86 86),Z2164,Z2164⟩,⟨Z2961,(R (R Z6380 u24 24) u88 88),Z2961,Z2961⟩,⟨Z3716,Z7192,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7233 u92 92),(R u65 Z26 65)⟩,⟨Z986,Z4724,Z986,Z986⟩,⟨Z2211,(R (R Z5490 u42 42) u112 112),Z2211,Z2211⟩,⟨(R u90 Z3006 90),Z6435,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z247,Z4008,(R (R Z7491 u24 24) u88 88),Z247⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4901,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5819 u42 42) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6721,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4248,(R Z7658 u92 92),Z512⟩,⟨(R Z1629 u30 30),(R Z5189 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2645,Z6042,Z2645,Z2645⟩,⟨(R u127 Z3297 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5312,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2824 63),Z6228,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3587,Z7026,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7287,(R u1 Z43 1)⟩,⟨Z1025,(R Z4777 u42 42),Z1025,Z1025⟩,⟨(R u36 Z2247 36),(R Z5636 u42 42),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3051 127),(R Z6488 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4124,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z302 15)⟩,⟨(R Z1388 u92 92),(R Z5076 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2529 113),(R (R Z5847 u42 42) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3218 94),Z6760,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z4294 u86 86),Z7740,(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R Z1762 u100 100),Z5209,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2688,Z6095,Z2688,Z2688⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4534,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2029,(R Z5350 u86 86),Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z6283,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R (R Z7316 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1086,(R Z4798 u86 86),Z1086,Z1086⟩,⟨Z2329,Z5699,Z2329,Z2329⟩,⟨Z3094,Z6580,Z3094,Z3094⟩⟩,⟨⟨Z353,(R Z4164 u42 42),(R (R Z7541 u24 24) u88 88),Z353⟩,⟨(R Z1471 u30 30),Z5101,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),(R Z5864 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3244 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4320,Z7833,Z669⟩,⟨(R u36 Z1828 36),(R Z5254 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2731 113),(R Z6135 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R (R Z6949 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z888 u26 26),Z4638,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2113,(R (R Z5390 u42 42) u86 86),Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3668,(R Z7134 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3911 u86 86),(R (R Z7403 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1181,Z4857,Z1181,Z1181⟩,⟨(R u102 Z2379 102),(R Z5737 u42 42),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3123 u92 92),Z6667,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z4204,(R (R Z7563 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R u94 Z1536 94),Z5171,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2577 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3263 127),Z6859,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4368,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R Z5295 u42 42),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2778 u38 38),(R (R Z6179 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3527,(R Z6977 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z960,Z4684,Z960,Z960⟩,⟨Z2173,(R Z5411 u86 86),Z2173,Z2173⟩,⟨(R Z2986 u42 42),(R (R Z6386 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3724,Z7199,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35693 ok35693)
